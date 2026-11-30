-- Prove2me | solution 1 for GroundTheory.Global.range_infiniteLocalNorm_eq_top_of_splitsCompletely
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:31.563289+00:00
-- url     : https://prove2.me/submissions/4f9a164e-cd7d-4e61-97f5-83168a3d10d4

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Theorems.hex_41.hex_a3.Thm_GroundTheory_Global_IdeleNorm_infiniteLocalNorm_mulSingle
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_Global_IdeleNorm_nonempty_infinitePlacesOver
import Theorems.hex_58.hex_f1.Thm_GroundTheory_Global_InfinitePlace_splitsCompletely_iff_forall_finrank
import Theorems.hex_bc.hex_00.Thm_GroundTheory_Global_splitsCompletely_iff_forall_finrank
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution (v : InfinitePlace K)
    (h : InfinitePlace.SplitsCompletely L v) : (infiniteLocalNorm L v).range = ⊤ := by
  classical
  obtain ⟨w⟩ := nonempty_infinitePlacesOver L v
  have hw := (InfinitePlace.splitsCompletely_iff_forall_finrank v).1 h w
  refine eq_top_iff.2 fun a _ ↦ ⟨Pi.mulSingle w (Units.map (algebraMap v.Completion
    (w : InfinitePlace L).Completion : v.Completion →* (w : InfinitePlace L).Completion) a), ?_⟩
  rw [infiniteLocalNorm_mulSingle]
  apply Units.ext
  rw [LocalField.coe_normUnits, Units.coe_map]
  exact (Algebra.norm_algebraMap (a : v.Completion)).trans (by rw [hw, pow_one])
end GroundTheory.Global
