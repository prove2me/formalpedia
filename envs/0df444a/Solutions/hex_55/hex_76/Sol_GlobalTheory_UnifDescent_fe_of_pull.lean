-- Prove2me | solution 1 for GlobalTheory.UnifDescent.fe_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:21.165984+00:00
-- url     : https://prove2.me/submissions/2f311d3e-4b06-45b4-868e-cd0e410dac55

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_42.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfOnto
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_30.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespondStatement
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBaseStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_e6.hex_dd.Thm_GlobalTheory_BoxFamily_trF_pr
import Theorems.hex_ad.hex_10.Thm_GlobalTheory_BoxFamily_unit_shuffle
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_FamFieldPull_gen_pr
import Theorems.hex_f6.hex_1e.Thm_GlobalTheory_FamFieldPull_trF_pr
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_80.hex_a6.Thm_GlobalTheory_ThetaBaseChange_exists_cmp
import Theorems.hex_66.hex_f8.Thm_GlobalTheory_ThetaBaseChange_exists_cmp_inv
import Theorems.hex_93.hex_ed.Thm_GlobalTheory_ThetaDescent_inv_cmp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_04.hex_59.Thm_P2M_GlobalTheory_ExpGTrans_fam_B_pull_88ae84d64707
import Theorems.hex_61.hex_45.Thm_P2M_GlobalTheory_ExpGTrans_fam__eq_f894241187e9
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifDescent
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D')
namespace GlobalTheory.UnifDescent
theorem _root_.solution (hG : GlobalFnsSt) (F : Type) [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
    (hT : (TF (R := R') F).hom ≫ specOf φ = (TF (R := R) F).hom) {k : ℕ} {f : ∀ α, D.SecB k α}
    {f' : ∀ α, D'.SecB k α} {s : Raw D F k} {s' : Raw D' F k} (hs : Restricts F s f) (hs' : Restricts F s' f')
    (hf : ∀ x, IsSecPull hD.w (D'.famφB x) (D.famφB (hD.xe x)) (DegPre.famε k) (prA hD) (f' x) (f (hD.xe x)))
    (H : DegPre.FamFE D' F k s') : DegPre.FamFE D F k s := by
  obtain ⟨Θ, h₁, h₂⟩ := ThetaBaseChange.exists_cmp hT (pull_grp hD).1.w
  obtain ⟨Λ, l₁, l₂⟩ := ThetaBaseChange.exists_cmp_inv hT (pull_grp hD).1
  have hΛ : Λ ≫ Θ = 𝟙 _ := ThetaDescent.inv_cmp l₁ l₂ h₁ h₂
  have hv : ∀ (x : D'.X) (r : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left) (z) {J J'}, Good D.P.L z J →
      Good D'.P.L z J' → sval (s (hD.xe x)) (r ≫ Θ) z J =
        (∏ κ, wGerm hD.w z J J' (r ≫ DegPre.famφ D' F x κ) ^ DegPre.famε k κ).val * sval (s' x) r z J' :=
    fun x r z J J' hJ hJ' => by
      have e := (hf x).val (ExpGTrans.famφB_pull hD x) (r ≫ (DegPre.prB D' F).left) z hJ hJ'
      have c : (r ≫ (DegPre.prB D' F).left) ≫ prA hD = (r ≫ Θ) ≫ (DegPre.prB D F).left := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (r ≫ ·) h₂.symm
      rw [c, SectionScalarValuation.secScal_sval (hs _) _ z hJ, SectionScalarValuation.secScal_sval (hs' _) _ z hJ'] at e
      simp only [Category.assoc, ← ExpGTrans.famφ_eq] at e
      exact e
  intro mu₀ α₀
  obtain ⟨mu, rfl⟩ := hD.xe.surjective mu₀
  obtain ⟨α, rfl⟩ := hD.xe.surjective α₀
  intro u hu hc
  obtain ⟨u', hu', hc'⟩ := (gen_fe (D := D') (F := F) hG k mu α).1
  refine (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).2 fun y J hJ => ?_
  obtain ⟨J', hJ'⟩ := BoxFamily.exists_good_at (Z := (DegPre.BF D F).left) D'.P.isLB y
  have e₁ := hv (α + k • mu) Λ y hJ hJ'
  have e₂ := hv α (Λ ≫ (DegPre.trF D' F mu).left) y hJ hJ'
  have e₃ := gen_pr hD F hT h₁ h₂ hG k α mu u' hu' hc' u hu hc Λ y hJ hJ'
  have e₄ := (secRel_iff D'.P.isLB _ _ _ _ _ _ _ _ _ u').1 (H _ _ u' hu' hc') _ Λ y J' hJ'
  have e₅ : (∏ a, wGerm hD.w y J J' (Λ ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) =
      (∏ a, wGerm hD.w y J J' (Λ ≫ DegPre.famφ D' F (α + k • mu) a) ^ DegPre.famε k a) *
      (∏ a, wGerm hD.w y J J' ((Λ ≫ (DegPre.trF D' F mu).left) ≫ DegPre.famφ D' F α a) ^
        DegPre.famε k a)⁻¹ := by
    simp only [Category.assoc]
    exact prod_sum₂ (K := Fin 4) (K' := Fin 4) _ rfl (prod_neg _ _ rfl)
  have c : (Λ ≫ (DegPre.trF D' F mu).left) ≫ Θ = 𝟙 _ ≫ (DegPre.trF D F (hD.xe mu)).left :=
    (Category.assoc _ _ _).trans ((congrArg (Λ ≫ ·) (trF_pr hD F hT h₁ h₂ mu)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hΛ)))
  rw [c] at e₂
  have e₁' := (congrArg (fun q => sval (s (hD.xe (α + k • mu))) q y J) hΛ).symm.trans e₁
  have e₃' := (congrArg (fun q => val u q y J) hΛ).symm.trans e₃
  rw [← map_nsmul, ← map_add]
  refine e₁'.trans (Eq.trans ?_ (congrArg₂ (· * ·) e₂ (congrArg Units.val e₃')).symm)
  rw [e₄, e₅]
  exact (BoxFamily.unit_shuffle _ _ _ _).symm
end GlobalTheory.UnifDescent
