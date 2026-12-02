-- Prove2me | solution 1 for GlobalTheory.CechOne.val_coboundary_first_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:01:42.50393+00:00
-- url     : https://prove2.me/submissions/6625d1df-1445-4b69-b6d9-2d0e88692ec0

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_CechOne_val_map
import Theorems.hex_42.hex_43.Thm_GlobalTheory_CechOne_val_nat
import Theorems.hex_bf.hex_d0.Thm_GlobalTheory_CechOne_cechPt_nat
import Theorems.hex_f5.hex_28.Thm_GlobalTheory_CechOne_cechPt_face
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_CechOne_cechPt_congr
import Theorems.hex_11.hex_49.Thm_GlobalTheory_CechOne_alternating_sum_two_terms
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.CechOne
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (t : (free R).obj ((cech (fB A B)).obj (op ⦋0⦌)) ⟶ F) :
    val (cobd t) (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B) =
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom)).hom
        (val t (Spec (CommRingCat.of B)) (P0 A B)) -
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom)).hom
        (val t (Spec (CommRingCat.of B)) (P0 A B)) := by
  have e : ∀ i : Fin 2, ((cech (fB A B)).δ i).app (op (Spec (CommRingCat.of (B ⊗[A] B)))) (P1 A B) =
      ((cech (fB A B)).obj (op ⦋0⦌)).map (y1 A B (i.succAbove 0)).op (P0 A B) := by
    intro i
    unfold P1 P0
    refine (cechPt_face (fB A B) 0 _ (y1 A B) (hy1 A B) i).trans ?_
    refine Eq.trans ?_ (cechPt_nat (fB A B) 0 (y1 A B (i.succAbove 0)) (fB A B) (fun _ => 𝟙 _) (fun _ => Category.id_comp _)).symm
    apply cechPt_congr
    · exact (hy1 A B _).symm
    · funext j
      fin_cases j
      simp
  change valHom R F _ (P1 A B) (cobd t) = _
  unfold cobd
  rw [map_sum, Fin.sum_univ_two]
  simp only [map_zsmul]
  simp only [valHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [val_map, val_map, e, e, val_nat, val_nat]
  exact (alternating_sum_two_terms _ _).trans rfl
end GlobalTheory.CechOne
