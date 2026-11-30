-- Prove2me | solution 1 for GroundTheory.Global.IdeleNorm.isOpen_range_infiniteLocalNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:47:43.164797+00:00
-- url     : https://prove2.me/submissions/b4c8f172-3c88-48ad-9eb0-edda7321fe0e

import Mathlib
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_68.hex_cd.Def_GroundTheory_GlobalFields_CompletionAtPlace_Integers
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Theorems.hex_41.hex_a3.Thm_GroundTheory_Global_IdeleNorm_infiniteLocalNorm_mulSingle
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_Global_IdeleNorm_nonempty_infinitePlacesOver
import Theorems.hex_18.hex_19.Thm_GroundTheory_Global_IdeleNorm_pow_mem_nhds_one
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
open IsDedekindDomain NumberField Filter Topology ValuativeRel
open AdeleBaseChange SemiLocal
open scoped NumberField.LiesOver TensorProduct
noncomputable section
open GroundTheory.Global.IdeleNorm
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global.IdeleNorm
theorem _root_.solution (v : InfinitePlace K) :
    IsOpen ((infiniteLocalNorm L v).range : Set (v.Completion)ˣ) := by
  classical
  obtain ⟨w⟩ := nonempty_infinitePlacesOver L v
  have hd : Module.finrank v.Completion (w : InfinitePlace L).Completion ≠ 0 :=
    Module.finrank_pos.ne'
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h := (Units.continuous_val (M := v.Completion)).tendsto 1
  rw [Units.val_one] at h
  refine Filter.mem_of_superset (h (pow_mem_nhds_one v hd)) fun u hu ↦ ?_
  obtain ⟨a, ha, hau⟩ := hu
  refine ⟨Pi.mulSingle w (Units.map (algebraMap v.Completion (w : InfinitePlace L).Completion :
    v.Completion →* (w : InfinitePlace L).Completion) (Units.mk0 a ha)), ?_⟩
  rw [infiniteLocalNorm_mulSingle]
  apply Units.ext
  rw [LocalField.coe_normUnits, Units.coe_map, Units.val_mk0]
  exact (Algebra.norm_algebraMap a).trans hau
end GroundTheory.Global.IdeleNorm
