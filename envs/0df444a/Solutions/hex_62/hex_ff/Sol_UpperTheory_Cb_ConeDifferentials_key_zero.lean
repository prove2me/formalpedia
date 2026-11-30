-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.key_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:29.376714+00:00
-- url     : https://prove2.me/submissions/96ce9cef-f932-4deb-8e5e-f8e3370c2227

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_c3.hex_1f.Thm_UpperTheory_Cb_ConeDifferentials_d_gen
import Theorems.hex_f5.hex_75.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127
import Theorems.hex_22.hex_c3.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___one_e0df287b417c
import Theorems.hex_46.hex_7d.Thm_UpperTheory_Cb_ConeDifferentials_L_good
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution (R : Type) [CommRing R] (s : Sx (hoc Z) 0 T) (h : Good Z f π e s) :
    (((((chainsP R).obj (hoc Z)).d 1 0).app W).hom (L Z f π e R 0 s)) =
    gen (hoc Z) 0 W (rs Z f s) - gen (hoc Z) 0 W (pt Z (e (π 0 s))) := by
  rw [L_good Z f π e R h, d_gen, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, cone_δ_zero,
    cone_δ_one, ← sub_eq_add_neg]
end UpperTheory.Cb.ConeDifferentials
