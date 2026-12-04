-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:25.703995+00:00
-- url     : https://prove2.me/submissions/e1387ca8-ab68-4c3a-adf3-8b56c29cf3ea

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (x : normOneGL K n) :
    archConv ν hβ hβc hβu g x = archConvFun ν β g x := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
