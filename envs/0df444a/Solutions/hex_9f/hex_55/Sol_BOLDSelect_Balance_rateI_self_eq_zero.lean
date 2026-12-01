-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:02:54.17123+00:00
-- url     : https://prove2.me/submissions/3afd601a-1b29-4a0d-a96e-680527e7d647

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) : rateI Fam x θ θ = 0 := by
  apply le_antisymm _ ?_
  · unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
    refine iSup_le fun l => ?_
    have key : ENNReal.ofReal (Real.exp (l * θ)) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (l * id ω)) ∂(Fam x θ) := by
      simp only [id]
      by_cases hi : Integrable (fun t : ℝ => Real.exp (l * t)) (Fam x θ)
      · rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        apply ENNReal.ofReal_le_ofReal
        have hc : ConvexOn ℝ Set.univ (fun t : ℝ => Real.exp (l * t)) := by
          have := convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ l)
          simpa [Function.comp_def, smul_eq_mul] using this
        have := hc.map_integral_le (μ := Fam x θ) (f := id) (s := Set.univ)
          (by fun_prop) isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hint
          (by simpa [Function.comp_def] using hi)
        simpa [hmean] using this
      · have : ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ω)) ∂(Fam x θ) = ⊤ := by
          by_contra hne
          exact hi ((lintegral_ofReal_ne_top_iff_integrable
            (by fun_prop) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).1 hne)
        rw [this]; exact le_top
    have hlog := ENNReal.log_monotone key
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    exact EReal.sub_nonpos.2 hlog
  · unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
    refine le_trans ?_ (le_iSup _ (0 : ℝ))
    simp
