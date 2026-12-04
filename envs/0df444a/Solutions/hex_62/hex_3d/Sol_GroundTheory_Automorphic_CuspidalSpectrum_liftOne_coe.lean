-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.liftOne_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:42:42.267664+00:00
-- url     : https://prove2.me/submissions/e59400a1-7adb-4b32-9825-83955740549b

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_0b.hex_c4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (F : normOneGL K n → ℂ) (x : normOneGL K n) :
    liftOne F (x : AdelicGLn.AdelicGL K n) = F x := by
  rw [liftOne, retractOne_coe]
end GroundTheory.Automorphic.CuspidalSpectrum
