-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.weight_condition_of_mean_excess
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:24:38.67322+00:00
-- url     : https://prove2.me/submissions/1acb3b6c-ffee-4310-94b9-458640f0e06a

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (h : MeanEx X K) : WeightVectorExists D L X K := by
  obtain ⟨hS, a, ha, b, hb, hZ⟩ := h
  unfold WeightVectorExists
  refine ⟨a, ha, b, hb, ?_⟩
  unfold WReq
  unfold ZZ at hZ
  have hc : cands D L K = candF D L K := rfl
  rw [hc]
  have h4 : ∑ p ∈ candF D L K, Real.log p / p *
      (2 * (if L.sc.x ^ (-L.sc.eps) < Sig X K a b p then (1 : ℝ) else 0) + 4 * Sig X K a b p) ≤
      4 * ∑ p ∈ candF D L K, Real.log p / p *
        ((if L.sc.x ^ (-L.sc.eps) < Sig X K a b p then (1 : ℝ) else 0) + Sig X K a b p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h0 : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hi : (0 : ℝ) ≤ if L.sc.x ^ (-L.sc.eps) < Sig X K a b p then 1 else 0 := by
      split_ifs <;> norm_num
    nlinarith
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
