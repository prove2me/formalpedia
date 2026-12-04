-- Prove2me | solution 1 for PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:36:47.804273+00:00
-- url     : https://prove2.me/submissions/c20dec35-7395-40d2-aef8-5510c9d58b03

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
theorem _root_.solution (K : Type) [Field K] [TopologicalSpace K] [ContinuousInv₀ K] [T1Space K] :
    GoodInv K := by
  refine ⟨?_, fun x hx => ?_⟩
  · have e : {x : K | IsUnit x} = {x | x ≠ 0} := by ext x; exact isUnit_iff_ne_zero
    rw [e]; exact isOpen_ne
  · rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hx.ne_zero
end PositivityTheory.jumpWindows.GoodInverseDenseRange
