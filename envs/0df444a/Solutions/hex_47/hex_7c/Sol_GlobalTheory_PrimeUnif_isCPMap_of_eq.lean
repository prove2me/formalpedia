-- Prove2me | solution 1 for GlobalTheory.PrimeUnif.isCPMap_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:54.548722+00:00
-- url     : https://prove2.me/submissions/5ed27467-6b94-4e37-9190-0bc653f799af

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_a5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCpPull
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespond
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompareUniformisationDataPullbackStatement
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegDataPsiOfSectionNonzeroFibresStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
import Definitions.hex_70.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformizationDataCompleteLocalPrimeStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_87.hex_ac.Thm_GlobalTheory_PreTorusInvariance_vals
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_vals
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.PrimeUnif
namespace GlobalTheory.PrimeUnif
theorem _root_.solution (hG : GlobalFnsSt) {V : Type} [CommRing V] [IsDomain V] {A : PolAV (Sp (FractionRing V))}
    {G' : Over (Sp V)} [GrpObj G'] [IsCommMonObj G'] [Smooth G'.hom] (gen : (Over.pullback (jK V)).obj G' ≅ A.A)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : CP G} {f : Sp V ⟶ S} {F : G'.left ⟶ G.left}
    {hw : F ≫ G.hom = G'.hom ≫ f} (P₁ P₂ : CP G') (e : P₂.L = P₁.L) {w} (h : IsCPMap P₁ P f F hw w) :
    ∃ w', IsCPMap P₂ P f F hw w' := by
  obtain ⟨L, c, s, hs, hr, hc⟩ := P₂
  obtain rfl : L = P₁.L := e
  let P₂ : CP G' := ⟨P₁.L, c, s, hs, hr, hc⟩
  have : Flat (G3 G').hom := by
    show Flat (pullback.fst G'.hom (pullback.fst G'.hom G'.hom ≫ G'.hom) ≫ G'.hom)
    infer_instance
  have h1 : Function.Surjective (pullback.snd G'.hom (jK V)).appTop.hom := by
    have hw : gen.hom.left ≫ A.A.hom = pullback.snd G'.hom (jK V) := Over.w gen.hom
    have : IsIso gen.hom.left := ((Over.forget _).mapIso gen).isIso_hom
    have : IsIso gen.hom.left.appTop := inferInstanceAs (IsIso (gen.hom.left.app ⊤))
    rw [← hw]
    exact surj_comp (ConcreteCategory.bijective_of_isIso gen.hom.left.appTop).2 (hG _ _ A.isAb).2
  let o : Over.mk (jK V) ⟶ G' := 1
  let o₃ : Over.mk (jK V) ⟶ G3 G' := lift o (lift o o)
  have es : ∀ (Z : Scheme.{0}) (r : Z ⟶ G'.left) (z : Z) (J), Good P₁.L.L z J → val P₁.sym r z J = val s r z J :=
    ValueForm.gen_unique_of_injective P₁.L.isLB (fun _ _ _ => rfl) (pullback.fst G'.hom (jK V))
      (ValueForm.app_generic_injective _) (pullback.snd _ _)
      (pullback.lift o.left (𝟙 _) ((Over.w o).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _) h1
      P₁.sym_gen hs fun y J hJ => by
        rw [pullback.lift_fst]
        exact (P₁.val_sym_one hJ).trans (P₂.val_sym_one hJ).symm
  have ec : ∀ (T : Over (Sp V)) (z : T.left) (J), Good P₁.L.L z J → ∀ x y u : T ⟶ G',
      cubV P₁.c z J x y u = cubV c z J x y u := fun T z J hJ x y u =>
    ValueForm.gen_unique_of_injective P₁.L.isLB (φ := thφ G' (x3 G')) (ε := thε) (φ' := thφ G' (x3 G')) (ε' := thε)
      (fun _ _ _ => rfl) (pullback.fst (G3 G').hom (jK V))
      (ValueForm.app_generic_injective _) (pullback.snd _ _)
      (pullback.lift o₃.left (𝟙 _) ((Over.w o₃).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
      (ValueForm.surjective_cube_baseChange hG _ A.isAb gen) P₁.c.isGen c.isGen
      (fun y J hJ => by
        rw [pullback.lift_fst]
        exact ((isCub_cubV P₁.c (T := Over.mk (jK V)) hJ).face 1 1).trans
          ((isCub_cubV c (T := Over.mk (jK V)) hJ).face 1 1).symm) _ _ z J hJ
  refine ⟨w, h.mul, h.gen, fun T z J' J hJ' hJ W hW => ?_⟩
  obtain ⟨a₁, a₂, a₃⟩ := h.vals T z J' J hJ' hJ W hW
  exact ⟨a₁, fun x => (a₂ x).trans (congrArg (W x⁻¹ * ·) (es _ x.left z J' hJ')),
    fun x y u => (a₃ x y u).trans (congrArg (W (x * y * u) * W x * W y * W u * ·) (ec T z J' hJ' x y u))⟩
end GlobalTheory.PrimeUnif
