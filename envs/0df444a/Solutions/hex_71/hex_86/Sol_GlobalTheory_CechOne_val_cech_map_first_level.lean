-- Prove2me | solution 1 for GlobalTheory.CechOne.val_cech_map_first_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:01:35.207792+00:00
-- url     : https://prove2.me/submissions/d292fc2a-e839-4329-8556-b259fb5eb1bf

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_CechOne_val_map
import Theorems.hex_42.hex_43.Thm_GlobalTheory_CechOne_val_nat
import Theorems.hex_56.hex_82.Thm_GlobalTheory_CechOne_map_cechPt
import Theorems.hex_bf.hex_d0.Thm_GlobalTheory_CechOne_cechPt_nat
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_CechOne_cechPt_congr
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
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) {B' : Type} [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B')
    (s : (free R).obj ((cech (fB A B)).obj (op ⦋1⦌)) ⟶ F) :
    val ((free R).map ((cechMap (fB A B) (fB A B') _ (spec_algHom φ)).app (op ⦋1⦌)) ≫ s)
        (Spec (CommRingCat.of (B' ⊗[A] B'))) (P1 A B') =
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.map φ φ).toRingHom)).hom
        (val s (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B)) := by
  rw [val_map]
  have e1 : ((cechMap (fB A B) (fB A B') _ (spec_algHom φ)).app (op ⦋1⦌)).app (op (Spec (CommRingCat.of (B' ⊗[A] B'))))
      (P1 A B') = cechPt (fB A B) 1 (Spec.map (CommRingCat.ofHom (algebraMap A (B' ⊗[A] B'))))
        (fun j => y1 A B' j ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
        (fun j => by rw [Category.assoc, spec_algHom φ, hy1 A B' j]) := by
    unfold P1
    apply map_cechPt
    apply WidePullback.hom_ext
    · intro j
      simp only [cechMap, Arrow.mapCechNerve]
      erw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π_assoc, WidePullback.lift_π, yoneda.map_comp]
      rfl
    · simp only [cechMap, Arrow.mapCechNerve]
      erw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base_assoc, WidePullback.lift_base]
      simp
  have e2 : cechPt (fB A B) 1 (Spec.map (CommRingCat.ofHom (algebraMap A (B' ⊗[A] B'))))
        (fun j => y1 A B' j ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
        (fun j => by rw [Category.assoc, spec_algHom φ, hy1 A B' j]) =
      ((cech (fB A B)).obj (op ⦋1⦌)).map (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map φ φ).toRingHom)).op
        (P1 A B) := by
    unfold P1
    refine Eq.trans ?_ (cechPt_nat (fB A B) 1 _ _ (y1 A B) (hy1 A B)).symm
    apply cechPt_congr
    · exact (spec_comp (algebraMap A (B ⊗[A] B)) (Algebra.TensorProduct.map φ φ).toRingHom (algebraMap A (B' ⊗[A] B'))
        (by rw [AlgHom.toRingHom_eq_coe]; exact AlgHom.comp_algebraMap _)).symm
    · funext j
      fin_cases j <;>
      · refine (spec_comp _ _ _ rfl).trans (spec_comp _ _ _ ?_).symm
        ext b
        simp
  rw [e1, e2, val_nat]
  rfl
end GlobalTheory.CechOne
