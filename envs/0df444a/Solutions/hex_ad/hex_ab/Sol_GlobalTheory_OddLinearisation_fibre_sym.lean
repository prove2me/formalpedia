-- Prove2me | solution 1 for GlobalTheory.OddLinearisation.fibre_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:18.365409+00:00
-- url     : https://prove2.me/submissions/23bb29bc-d402-4382-90e2-373fb321ebc9

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_b5.hex_a2.Thm_GlobalTheory_OddLinearisation_inv_comm
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_22.hex_46.Thm_GlobalTheory_KerPow_HasGen_of_range
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_19.hex_10.Thm_GlobalTheory_KerPow_hasGen_of_trivial
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a0.hex_34.Thm_GlobalTheory_PolBaseChange_inv_comm
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_32.hex_78.Thm_GlobalTheory_ThetaSplit_exists_gen_lbPow
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
variable {S S' : Scheme.{0}} {A : Over S} [GrpObj A] {M : LB A.left} {x : S' ⟶ S}
namespace GlobalTheory.OddLinearisation
theorem _root_.solution [Subsingleton S'] [Nonempty S'] (hM : M.IsLB) (P : Out.PolAV S') {φ : P.A.left ⟶ A.left}
    (hp : IsGrpPullback P.A A x φ) {n : ℕ} (hw : LBIso (lbPow P.L n) (M.pull φ)) :
    HasGen M (K := Fin 2) (fun k => φ ≫ (![𝟙 A, (𝟙 A)⁻¹] k).left) ![1, -1] := by
  obtain ⟨U, hU, t, ht⟩ := P.sym (Classical.arbitrary S')
  have h₀ : HasGen P.L (K := Fin 2) (fun k => (P.A.hom ⁻¹ᵁ U).ι ≫ ![((𝟙 P.A)⁻¹).left, 𝟙 _] k) ![1, -1] :=
    HasGen.pull ⟨t, ht⟩ (𝟙 _) fun k => by
      fin_cases k
      · exact (Category.id_comp _).trans (congrArg (fun q : P.A ⟶ P.A => (P.A.hom ⁻¹ᵁ U).ι ≫ q.left)
          (Category.id_comp (GrpObj.inv : P.A ⟶ P.A)).symm)
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h₁ : HasGen P.L (K := Fin 2) ![((𝟙 P.A)⁻¹).left, 𝟙 _] ![1, -1] :=
    h₀.of_range (𝟙 _) (fun y => by
      show P.A.hom y ∈ U
      rw [Subsingleton.elim (P.A.hom y) (Classical.arbitrary S')]; exact hU) fun k => Category.id_comp _
  have h₂ : ∀ j : ℕ, HasGen P.L (K := Fin 2) ![𝟙 _, ((𝟙 P.A)⁻¹).left] ![(j : ℤ), -(j : ℤ)] := fun j => by
    induction j with
    | zero => exact hasGen_of_trivial P.isLB fun U _ h => by simp
    | succ j ih =>
      refine ih.comb P.isLB h₁ fun U _ h => ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_inv]
      push_cast
      module
  obtain ⟨a, ha⟩ := h₂ n
  obtain ⟨w, hw⟩ := hw
  obtain ⟨b, hb, -⟩ := exists_gen_lbPow n (ε := ![1, -1]) (fun k => by fin_cases k <;> simp) a ha 1
  obtain ⟨g, hg, -⟩ := exists_up ((isGen_iff w).1 hw) hM (DVR.linComb_isLB P.L P.isLB _ _) b hb
  refine HasGen.pull ⟨g, hg⟩ (𝟙 _) fun k => (Category.id_comp _).trans ?_
  fin_cases k
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact inv_comm hp
end GlobalTheory.OddLinearisation
