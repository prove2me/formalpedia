-- Prove2me | solution 1 for LateralTheory.KummerTheory.extOne_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:17:54.466139+00:00
-- url     : https://prove2.me/submissions/e1c2ebe7-6738-44f7-881f-2715b158b96f

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_ea.hex_bf.Def_Development_EtaleCohomology_KummerTheory_StalkPf
import Theorems.hex_e7.hex_eb.Thm_LateralTheory_KummerTheory_inv_sch
import Theorems.hex_7d.hex_58.Thm_LateralTheory_KummerTheory_unit_spec
import Theorems.hex_61.hex_bf.Thm_LateralTheory_KummerTheory_pull_zsmul
import Theorems.hex_86.hex_27.Thm_P2M_LateralTheory_KummerTheory_cast_cast__5c759a363580
import Theorems.hex_55.hex_14.Thm_LateralTheory_KummerTheory_pull_cast
import Theorems.hex_2d.hex_1d.Thm_P2M_LateralTheory_KummerTheory_cast_smul__c4262b203105
import Theorems.hex_14.hex_97.Thm_LateralTheory_KummerTheory_cup_cast_r
import Theorems.hex_78.hex_cb.Thm_LateralTheory_KummerTheory_cup_smul_r
import Theorems.hex_8b.hex_85.Thm_LateralTheory_KummerTheory_unit_map
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : ExtOne := by
  intro h6n h6r q _ X R A p s hq a i x t
  have hI := inv_sch q (unit_spec q hq)
  have hP := inv_sch q (unit_map q (pullback.snd p (Spec.map s)) (unit_spec q hq))
  unfold ext
  rw [pull_cast, pull_zsmul, (h6n q).2.1 _ hI, cup_cast_r, cup_smul_r, (h6r q _).2.2, (h6r q _).1 hP]
  simp only [mul_zero, Int.negOnePow_zero, one_smul, cast_smul', cast_cast']
  rfl
end LateralTheory.KummerTheory
