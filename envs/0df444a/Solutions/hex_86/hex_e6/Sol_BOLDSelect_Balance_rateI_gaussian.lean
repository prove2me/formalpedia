-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:02:35.657152+00:00
-- url     : https://prove2.me/submissions/d8260af4-2eb1-412d-aedf-a2657dcc40dc

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gau_logMGF_gaussianReal (θ : ℝ) (v : ℝ≥0) (l : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF (gaussianReal θ v) id l
      = ((θ * l + (v : ℝ) * l ^ 2 / 2 : ℝ) : EReal) := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  have hint : Integrable (fun ω : ℝ => Real.exp (l * id ω)) (gaussianReal θ v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := θ) (v := v) l
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
  have hm : ∫ ω, Real.exp (l * id ω) ∂(gaussianReal θ v) = Real.exp (θ * l + (v : ℝ) * l ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := θ) (v := v)) l
    simpa [mgf] using this
  rw [hm, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (x : Fin M) (u θ : ℝ) :
    rateI Fam x u θ = (((u - θ) ^ 2 / (2 * (s x : ℝ)) : ℝ) : EReal) := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  have hv : 0 < (s x : ℝ) := by
    have := hs x
    exact lt_of_le_of_ne (s x).2 (fun h => this (by exact_mod_cast h.symm))
  have key : ∀ l : ℝ, ((l * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l
      = ((l * u - (θ * l + (s x : ℝ) * l ^ 2 / 2) : ℝ) : EReal) := by
    intro l
    rw [hFam, gau_logMGF_gaussianReal, EReal.coe_sub]
  simp_rw [key]
  apply le_antisymm
  · refine iSup_le fun l => ?_
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((s x : ℝ) * l - (u - θ))]
  · refine le_iSup_of_le ((u - θ) / (s x : ℝ)) ?_
    refine EReal.coe_le_coe_iff.mpr (le_of_eq ?_)
    field_simp
    ring

