-- Prove2me | solution 1 for LateralTheory.KummerTheory.PrimitiveRootTorsion.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:46.88027+00:00
-- url     : https://prove2.me/submissions/9549108a-032d-4df0-9c44-4b6c7951d386

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
import Theorems.hex_de.hex_1f.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_neZero_res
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
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] [IsLocalRing B]
namespace LateralTheory.KummerTheory.PrimitiveRootTorsion
theorem _root_.solution (hq : IsUnit (q : B)) {u v : B} (hu : u ^ q = 1) (hv : v ^ q = 1)
    (h : residue B u = residue B v) : u = v := by
  have hq' := neZero_res hq
  have hS : IsUnit (∑ i ∈ Finset.range q, u ^ i * v ^ (q - 1 - i)) := by
    apply isUnit_of_map_unit (residue B)
    rw [map_sum]
    simp only [map_mul, map_pow, h]
    rw [geom_sum₂_self]
    have hv' : residue B v ^ q = 1 := by rw [← map_pow, hv, map_one]
    have hu1 : IsUnit (residue B v) := IsUnit.of_pow_eq_one hv' (NeZero.ne q)
    exact (isUnit_iff_ne_zero.2 (NeZero.ne _)).mul (hu1.pow _)
  have e := geom_sum₂_mul u v q
  rw [hu, hv, sub_self] at e
  exact sub_eq_zero.1 ((hS.mul_right_eq_zero).1 e)
end LateralTheory.KummerTheory.PrimitiveRootTorsion
