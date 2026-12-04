-- Prove2me | solution 1 for GlobalTheory.InfConj.continuous_liftMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:31.246185+00:00
-- url     : https://prove2.me/submissions/52b94d1e-7e85-4df6-957b-31b456cc7d18

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_d9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjArchUnipotentMemNhdsOne
import Theorems.hex_76.hex_50.Thm_GlobalTheory_InfConj_continuous_mixedSpace_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology Filter
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.InfConj
namespace GlobalTheory.InfConj
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a : ℕ) : Continuous (liftMat E a) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Continuous.prodMk ((continuous_mixedSpace_symm E).comp ?_) continuous_const
  exact (continuous_apply j).comp (continuous_apply i)
end GlobalTheory.InfConj
