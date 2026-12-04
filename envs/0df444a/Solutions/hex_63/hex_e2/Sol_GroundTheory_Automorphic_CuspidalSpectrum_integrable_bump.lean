-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.integrable_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:28.66372+00:00
-- url     : https://prove2.me/submissions/bfaa534f-fa65-4657-b768-0ee77aa321bd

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
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n)) :
    Integrable (fun A : ArchUnits K n => β A) ν := by
  refine (hβ.comp Units.continuous_val).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.intro (isCompact_unitsSupport hβc hβu) fun A hA =>
    image_eq_zero_of_notMem_tsupport (f := β) hA
end GroundTheory.Automorphic.CuspidalSpectrum
