import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Bound states on locally deformed planes at every attractive coupling

Companion to LeakyPlane.tex. Lean 4.19.0 with mathlib v4.19.0.
This file verifies five steps of the paper. The geometry, operator theory,
Sobolev estimates and integral constructions are supplied in the manuscript.
Their consequences enter the lemmas below as explicit hypotheses.

* chordStrict applies to the Yukawa kernel up to its positive constant factor.
* correlation and translatedError prove the Hilbert space estimate of Lemma 5
  at fixed direction, line displacement and averaging parameter, in real L²(ds dp).
* thresholdSurplus compares the absolute cutoff error to the fixed chord gain.
* leakyPlane uses the trace and mass estimates to bound the shifted Rayleigh
  numerator from above by a strictly negative quantity after multiplication by N.
-/

open Filter

namespace WaveChecks
open scoped InnerProductSpace

/-- The exponential kernel e^(-κr) / r is strictly decreasing on positive radii. -/
theorem chordStrict {κ d ℓ : ℝ} (hk : 0 < κ) (hd : 0 < d) (hlt : d < ℓ) :
    Real.exp (-κ * ℓ) / ℓ < Real.exp (-κ * d) / d := by
  have hℓ := hd.trans hlt
  have hexp : Real.exp (-κ * ℓ) < Real.exp (-κ * d) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hlt (neg_lt_zero.mpr hk))
  apply (div_lt_div_iff₀ hℓ hd).mpr
  exact (mul_lt_mul_of_pos_right hexp hd).trans
    (mul_lt_mul_of_pos_left hlt (Real.exp_pos _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- F is the original cutoff, Y and Z its translations. Equal norms turn
the constant part of the difference into an exact negative square. -/
theorem correlation (F Y Z : E) (hy : ‖Y‖ = ‖F‖) (hz : ‖Z‖ = ‖F‖) :
    ⟪Y, Z⟫_ℝ - ‖F‖ ^ 2 = -(‖Y - Z‖ ^ 2 / 2) := by
  rw [norm_sub_sq_real, hy, hz]
  ring

/-- In the application G = b - 1. Multiplication by Z and by F gives
contractions U and V on L². Then U(Y-F) + V(Z-F) = YZ - F².
D is |L| times the L² norm of the line derivative. -/
theorem translatedError (F Y Z G : E) (U V : E → E) {D : ℝ}
    (hy : ‖Y‖ = ‖F‖) (hz : ‖Z‖ = ‖F‖)
    (hU : ∀ a, ‖U a‖ ≤ ‖a‖) (hV : ∀ a, ‖V a‖ ≤ ‖a‖)
    (hD : ‖Y - F‖ + ‖Z - F‖ ≤ D) :
    |(⟪Y, Z⟫_ℝ - ‖F‖ ^ 2) + ⟪G, U (Y - F) + V (Z - F)⟫_ℝ|
        ≤ D ^ 2 / 2 + ‖G‖ * D := by
  have hdist : ‖Y - Z‖ ≤ D := by
    have h := norm_sub_le_norm_sub_add_norm_sub Y F Z
    rw [norm_sub_rev F Z] at h
    exact h.trans hD
  have hprod : ‖U (Y - F) + V (Z - F)‖ ≤ D :=
    (norm_add_le _ _).trans ((add_le_add (hU _) (hV _)).trans hD)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [correlation F Y Z hy hz, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
      (by norm_num)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))


/-- A fixed positive gain beats an error tending to zero in absolute size.
The norm N can diverge with the cutoff radius. -/
theorem thresholdSurplus (B M N err : ℝ → ℝ) {α c : ℝ}
    (hc : 0 < c)
    (hlim : Filter.Tendsto err Filter.atTop (nhds 0))
    (hg : ∀ᶠ R in Filter.atTop, M R + c ≤ B R)
    (ha : ∀ᶠ R in Filter.atTop, |M R - N R / α| ≤ err R) :
    ∀ᶠ R in Filter.atTop, N R / α + c / 2 < B R := by
  have he := hlim.eventually (gt_mem_nhds (half_pos hc))
  filter_upwards [hg, ha, he] with R h1 h2 h3
  linarith only [h1, (abs_le.mp h2).1, h3]

/-- The strict surplus and the trace inequality imply a negative shifted
Rayleigh numerator and an explicit bound on its size. -/
theorem leakyPlane
    {α κ m c N B M err trace2 q : ℝ}
    (ha : 0 < α) (hk : 0 < κ) (hm : 0 < m) (hc : 0 < c) (hN : 0 < N)
    (hB : M + c ≤ B) (hM : N / α - err ≤ M) (he : err ≤ c / 2)
    (ht : B ^ 2 ≤ N * trace2) (hmass : κ ^ 2 * m ≤ B)
    (hq : q = B - α * trace2) :
    N * q ≤ -(α * c / 2) * (κ ^ 2 * m) ∧ q < 0 := by
  have h1 : N / α ≤ B - c / 2 := by linarith only [hB, hM, he]
  have h2 : N ≤ (B - c / 2) * α := (div_le_iff₀ ha).mp h1
  have h3 : 0 < κ ^ 2 * m := by positivity
  have h4 : 0 < α * c / 2 := by positivity
  have h5 : N * q ≤ -(α * c / 2) * (κ ^ 2 * m) := by
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_right h2 (h3.le.trans hmass),
      mul_le_mul_of_nonneg_left ht ha.le,
      mul_le_mul_of_nonneg_left hmass h4.le]
  refine ⟨h5, ?_⟩
  by_contra! hq0
  have hn := mul_nonneg hN.le hq0
  have hp := mul_pos h4 h3
  linarith only [hn, hp, h5]

end WaveChecks
