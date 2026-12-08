-- Prove2me | solution 1 for GlobalTheory.T.realLieSmoothing_mem_slowlyIncreasing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:40:47.705543+00:00
-- url     : https://prove2.me/submissions/b45a5eb7-4f4e-493e-952f-dbfbdc034c43

import Mathlib
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_cb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasingStatement
import Theorems.hex_53.hex_bb.Thm_GlobalTheory_AutGrowth_smoothing_mem_growth
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] (α : Lie E a → ℂ), IsTest (invSet E a) α → ∀ f ∈ growth E a, smoothing ν α f ∈ growth E a := by
  first | exact @GlobalTheory.AutGrowth.smoothing_mem_growth | exact GlobalTheory.AutGrowth.smoothing_mem_growth | (intros; apply GlobalTheory.AutGrowth.smoothing_mem_growth <;> assumption)
end _root_.GlobalTheory.T
