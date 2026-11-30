-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.ZZ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:51:08.666406+00:00
-- url     : https://prove2.me/submissions/8689398b-76fe-4af8-984a-e635171bf1ee

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_42.hex_a0.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_candF
import Theorems.hex_a1.hex_a4.Thm_Formalism_MainNotions_AuxBlock8_Pf_markov_ind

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
theorem _root_.solution (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (hS : ∀ p, Cand D L K p → 0 ≤ Sig X K a b p) :
    ZZ X K a b ≤ ∑ p ∈ candF D L K, Real.log p / p * (L.sc.x ^ L.sc.eps + 1) * Sig X K a b p := by
  unfold ZZ
  refine Finset.sum_le_sum fun p hp => ?_
  have hc : Cand D L K p := (mem_candF.mp hp).2
  have h0 : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  have := markov_ind L.sc (Sig X K a b p) (hS p hc)
  rw [add_mul, one_mul]
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
