-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.tensor_locally_zero_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:39.079337+00:00
-- url     : https://prove2.me/submissions/841adc4d-f56c-4d20-ac91-b1207077dda1

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_EtC_FlatTens_loc_trans
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_EtC_FlatTens_loc_finset
import Theorems.hex_03.hex_81.Thm_GlobalTheory_EtC_FlatTens_key_alg
import Theorems.hex_e2.hex_ef.Thm_GlobalTheory_EtC_FlatTens_nat_apply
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
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {A B M N : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : A ⟶ M) (g : B ⟶ N)
    (hfs : ∀ (U : Scheme.{0}) (y : M.obj (op U)), Loc U fun V k => ∃ x, (f.app (op V)).hom x = (M.map k.op).hom y)
    (hgs : ∀ (U : Scheme.{0}) (y : N.obj (op U)), Loc U fun V k => ∃ x, (g.app (op V)).hom x = (N.map k.op).hom y)
    (hfi : ∀ (U : Scheme.{0}) (x : A.obj (op U)), (f.app (op U)).hom x = 0 → x ∈ locZero A U)
    (hgi : ∀ (U : Scheme.{0}) (x : B.obj (op U)), (g.app (op U)).hom x = 0 → x ∈ locZero B U)
    (U : Scheme.{0}) (y : A.obj (op U) ⊗[ULift.{1} R] B.obj (op U))
    (hy : TensorProduct.map (f.app (op U)).hom (g.app (op U)).hom y = 0) : y ∈ locZero2 A B U := by
  obtain ⟨A0, B0, I1, J1, hA, hB, y0, ⟨sI, hsI⟩, ⟨sJ, hsJ⟩, rfl, hy0⟩ := key_alg _ _ y hy
  have cI := loc_finset sI (fun m _ => hfs U m)
  have cJ := loc_finset sJ (fun m _ => hgs U m)
  refine loc_trans (loc_mono (fun V k h => ?_) (loc_and cI cJ))
  obtain ⟨hI, hJ⟩ := h
  have lI : I1 ≤ (LinearMap.range (f.app (op V)).hom).comap (M.map k.op).hom := by
    rw [← hsI, Submodule.span_le]
    intro m hm
    obtain ⟨x, hx⟩ := hI m hm
    exact ⟨x, hx⟩
  have lJ : J1 ≤ (LinearMap.range (g.app (op V)).hom).comap (N.map k.op).hom := by
    rw [← hsJ, Submodule.span_le]
    intro m hm
    obtain ⟨x, hx⟩ := hJ m hm
    exact ⟨x, hx⟩
  set yV := TensorProduct.map (A.map k.op).hom (B.map k.op).hom (TensorProduct.map A0.subtype B0.subtype y0) with hyV
  have e1 : (f.app (op V)).hom.rangeRestrict ∘ₗ (A.map k.op).hom ∘ₗ A0.subtype =
      ((M.map k.op).hom.restrict (fun x hx => lI hx)) ∘ₗ (f.app (op U)).hom.restrict hA :=
    LinearMap.ext fun a => Subtype.ext (nat_apply f k.op a.1)
  have e2 : (g.app (op V)).hom.rangeRestrict ∘ₗ (B.map k.op).hom ∘ₗ B0.subtype =
      ((N.map k.op).hom.restrict (fun x hx => lJ hx)) ∘ₗ (g.app (op U)).hom.restrict hB :=
    LinearMap.ext fun a => Subtype.ext (nat_apply g k.op a.1)
  have hker : yV ∈ LinearMap.ker (TensorProduct.map (f.app (op V)).hom.rangeRestrict (g.app (op V)).hom.rangeRestrict) := by
    have ec : TensorProduct.map (f.app (op V)).hom.rangeRestrict (g.app (op V)).hom.rangeRestrict ∘ₗ
        TensorProduct.map (A.map k.op).hom (B.map k.op).hom ∘ₗ TensorProduct.map A0.subtype B0.subtype =
        TensorProduct.map ((M.map k.op).hom.restrict (fun x hx => lI hx)) ((N.map k.op).hom.restrict (fun x hx => lJ hx)) ∘ₗ
        TensorProduct.map ((f.app (op U)).hom.restrict hA) ((g.app (op U)).hom.restrict hB) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, e1, e2, TensorProduct.map_comp]
    rw [LinearMap.mem_ker, hyV]
    exact (LinearMap.congr_fun ec y0).trans (by rw [LinearMap.comp_apply, hy0, map_zero])
  rw [TensorProduct.map_ker (LinearMap.exact_subtype_ker_map _) (LinearMap.surjective_rangeRestrict _)
    (LinearMap.exact_subtype_ker_map _) (LinearMap.surjective_rangeRestrict _)] at hker
  have hle : LinearMap.range (LinearMap.lTensor (A.obj (op V)) (LinearMap.ker (g.app (op V)).hom.rangeRestrict).subtype) ⊔
      LinearMap.range (LinearMap.rTensor (B.obj (op V)) (LinearMap.ker (f.app (op V)).hom.rangeRestrict).subtype) ≤
      locZero2 A B V := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul a b =>
        have hb : (g.app (op V)).hom b.1 = 0 := by
          have := b.2
          rw [LinearMap.mem_ker] at this
          exact congrArg Subtype.val this
        refine loc_mono (fun W k' h => ?_) (hgi V b.1 hb)
        change TensorProduct.map _ _ (a ⊗ₜ b.1) = 0
        rw [TensorProduct.map_tmul, h, TensorProduct.tmul_zero]
    · rintro _ ⟨u, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul a b =>
        have ha : (f.app (op V)).hom a.1 = 0 := by
          have := a.2
          rw [LinearMap.mem_ker] at this
          exact congrArg Subtype.val this
        refine loc_mono (fun W k' h => ?_) (hfi V a.1 ha)
        change TensorProduct.map _ _ (a.1 ⊗ₜ b) = 0
        rw [TensorProduct.map_tmul, h, TensorProduct.zero_tmul]
  refine loc_mono (fun W k' h => ?_) (hle hker)
  rw [op_comp, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, TensorProduct.map_comp,
    LinearMap.comp_apply]
  exact h
end GlobalTheory.EtC.FlatTens
