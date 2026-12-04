-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.tsupport_subset_of_matExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:50:18.823105+00:00
-- url     : https://prove2.me/submissions/a5aaba83-9ce2-4fe6-8d02-c970b6ec20c7

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
import Theorems.hex_30.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_matExt_eq_zero
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {κ : archGroup K n → ℂ} (hκ : HasCompactSupport κ)
    {f : ArchMatrix K n → ℝ} (hf : ∀ M, matExt K n κ M = 0 → f M = 0) :
    tsupport f ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n) := by
  set S : Set (ArchMatrix K n) :=
    (fun a : archGroup K n => ((a : ArchUnits K n) : ArchMatrix K n)) '' tsupport κ
  have hS : IsCompact S := hκ.isCompact.image (Units.continuous_val.comp continuous_subtype_val)
  have hsub : tsupport f ⊆ S := by
    refine closure_minimal (fun M hM => ?_) hS.isClosed
    by_contra hMS
    exact hM (hf M (matExt_eq_zero hMS))
  refine hsub.trans ?_
  rintro _ ⟨a, -, rfl⟩
  exact ⟨a, rfl⟩
end GroundTheory.Automorphic.CuspidalSpectrum
