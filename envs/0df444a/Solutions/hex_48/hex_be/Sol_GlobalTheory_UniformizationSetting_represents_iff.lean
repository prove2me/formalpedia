-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.represents_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:11:06.192222+00:00
-- url     : https://prove2.me/submissions/713beece-a4b6-4916-8fa2-929a4742adc1

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_UniformizationSetting_exists_genWt_of_base
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [IsCommMonObj G] {P : CP G} {X : Type} [AddCommGroup X] {f : Spec (CommRingCat.of A) ⟶ S}
    {G₁ : Over (Spec (CommRingCat.of A))} [GrpObj G₁] [IsCommMonObj G₁] {F : G₁.left ⟶ G.left}
    {h : F ≫ G.hom = G₁.hom ≫ f} {L : Level P X f G₁ F h} {B : Over S} [GrpObj B] [IsCommMonObj B] {M : CP B}
    (r : L.Red M) (c : 𝟙_ (Over S) ⟶ B) (χ : X) :
    r.Represents c χ ↔ ∃ u : LB.Gen ((LB.LinComb M.L.L (K := Fin 2) ![((toUnit B ≫ c) * 𝟙 B).left, 𝟙 B.left]
      ![-1, 1]).pull (L.Q.q.left ≫ r.toB)), u.IsGen ∧ ∀ j, IsWt L.Q.i _ (u.s j).val χ := by
  have := L.Q.q_hom
  have q₁ : ∀ (Z : Over _) (t : Z ⟶ splitTorus _ X) (g : Z ⟶ G₁),
      ((t ≫ L.Q.i) * g).left ≫ L.Q.q.left = g.left ≫ L.Q.q.left := fun Z t g =>
    congrArg (fun k => k.left) (show ((t ≫ L.Q.i) * g) ≫ L.Q.q = g ≫ L.Q.q by
      rw [MonObj.mul_comp, Category.assoc, L.Q.isKernel.w, ← Category.assoc, toUnit_unique (t ≫ toUnit _) (toUnit _),
        ← Hom.one_def, _root_.one_mul])
  have q₂ : ∀ (Z : Over _) (t : Z ⟶ splitTorus _ X) (g : Z ⟶ G₁),
      ((t ≫ L.Q.i) * g).left ≫ L.Q.q.left ≫ r.toB = g.left ≫ L.Q.q.left ≫ r.toB := fun Z t g => by
    rw [← Category.assoc, q₁, Category.assoc]
  let c₀ : S ⟶ B.left := c.left
  have e₁ : (L.Q.q.left ≫ r.toB) ≫ ((toUnit B ≫ c) * 𝟙 B).left = L.Q.q.left ≫ r.lamφ c 0 := by
    have : r.pt ≫ ((toUnit B ≫ c) * 𝟙 B) = (toUnit _ ≫ c) * r.pt := by
      rw [MonObj.comp_mul, comp_toUnit_assoc, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (fun k => L.Q.q.left ≫ k.left) this)
  have e₂ : G₁.hom ≫ f ≫ c₀ = L.Q.q.left ≫ r.lamφ c 1 := by
    show _ = L.Q.q.left ≫ (toUnit (Over.mk (L.Q.B.hom ≫ f))).left ≫ c.left
    rw [Rosenlicht.toUnit_left, ← Over.w L.Q.q]
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
  have e₃ : (L.Q.q.left ≫ r.toB) ≫ 𝟙 _ = L.Q.q.left ≫ r.lamφ c 2 := Category.comp_id _
  have e₄ : G₁.hom ≫ f ≫ eSec B = L.Q.q.left ≫ r.lamφ c 3 := by
    show _ = L.Q.q.left ≫ (1 : Over.mk (L.Q.B.hom ≫ f) ⟶ B).left
    rw [one_left, ← Over.w L.Q.q]
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
  constructor
  · refine exists_genWt_of_base M.L.isLB q₁ q₂ (DVR.exists_gen_of_local M.L.L M.L.isLB (K := Fin 2)
      ![f ≫ c₀, f ≫ eSec B] ![-1, 1]) fun U _ k => ?_
    rw [Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two, ← e₁, ← e₂, ← e₃, ← e₄]
    apply Additive.ofMul.injective
    simp
    abel
  · refine exists_genWt_of_base M.L.isLB q₂ q₁ (DVR.exists_gen_of_local M.L.L M.L.isLB (K := Fin 2)
      ![f ≫ c₀, f ≫ eSec B] ![1, -1]) fun U _ k => ?_
    rw [Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two, ← e₁, ← e₂, ← e₃, ← e₄]
    apply Additive.ofMul.injective
    simp
    abel
end GlobalTheory.UniformizationSetting
