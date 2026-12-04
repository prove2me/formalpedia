-- Prove2me | solution 1 for GlobalTheory.UnifDescent.fe_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:15.825543+00:00
-- url     : https://prove2.me/submissions/0425cd83-bf2b-4ebe-bd53-8bd83f276bf2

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
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_17.hex_a8.Thm_GlobalTheory_FamPull_comp_trF
import Theorems.hex_13.hex_11.Thm_GlobalTheory_FamPull_famFE_iff
import Theorems.hex_70.hex_94.Thm_GlobalTheory_FamPull_sval_eq_of_app_injective
import Theorems.hex_cf.hex_d0.Thm_GlobalTheory_FamPull_val_feUnit
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.UnifDescent
theorem _root_.solution (hG : GlobalFnsSt) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}
    {f : ∀ α, D.SecB k α} {t : Raw D F k} {s : Raw D (FractionRing R) k} (ht : Restricts F t f)
    (hs : Restricts (FractionRing R) s f) (H : DegPre.FamFE D F k t) : DegPre.FamFE D (FractionRing R) k s := by
  intro mu α u hu hc
  have hj : jFK (R := R) (FractionRing R) = 𝟙 _ := Spec.map_id _
  let a : TF (R := R) F ⟶ TF (R := R) (FractionRing R) := Over.homMk (jFK (R := R) F) (by
    show _ ≫ jFK (R := R) (FractionRing R) ≫ jK R = _
    rw [hj, Category.id_comp]; rfl)
  let π : DegPre.BF D F ⟶ DegPre.BF D (FractionRing R) := a ▷ D.P.A
  have p₁ : π ≫ fst _ _ = fst _ _ ≫ a := whiskerRight_fst _ _
  have p₂ : π ≫ DegPre.prB D (FractionRing R) = DegPre.prB D F := whiskerRight_snd _ _
  have hinj : ∀ U, Function.Injective (π.left.app U).hom := by
    have sq : IsPullback π.left (fst (TF (R := R) F) D.P.A).left (fst (TF (R := R) (FractionRing R)) D.P.A).left
        a.left := by
      refine IsPullback.of_right (h₁₂ := (DegPre.prB D (FractionRing R)).left) (v₁₃ := D.P.A.hom)
        (h₂₂ := (TF (R := R) (FractionRing R)).hom) ?_ (congrArg (fun q => q.left) p₁)
        (IsPullback.of_hasPullback (TF (R := R) (FractionRing R)).hom D.P.A.hom).flip
      rw [← Over.comp_left, p₂, Over.w a]
      exact (IsPullback.of_hasPullback (TF (R := R) F).hom D.P.A.hom).flip
    have := D.P.isAb.smooth
    have : Flat (fst (TF (R := R) (FractionRing R)) D.P.A).left := by
      show Flat (pullback.fst _ _)
      infer_instance
    have hq : QuasiCompact a.left := inferInstanceAs (QuasiCompact (Spec.map _))
    have : IsDominant a.left := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (algebraMap (FractionRing R) F).injective).le.trans bot_le)⟩
    have : IsReduced (TF (R := R) (FractionRing R)).left := inferInstanceAs (IsReduced (Spec _))
    have := IsSchemeTheoreticallyDominant.of_isDominant a.left
    have : IsSchemeTheoreticallyDominant π.left := IsSchemeTheoreticallyDominant.of_isPullback sq.flip
    have : QuasiCompact π.left := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip hq
    exact fun U => π.left.app_injective U
  refine (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).2 fun y J hJ => ?_
  refine Eq.trans (FamPull.sval_eq_of_app_injective D.P.isLB (u := s (α + k • mu))
    (u' := pullMulSec (s α) (DegPre.trF D _ mu).left u hu) (fun U _ h => ?_) π.left hinj (fun y J hJ => ?_) _ _ y J hJ)
    (sval_pullMulSec _ _ _ _ _ y hJ)
  · simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, DegPre.deltaφ, DegPre.deltaε, zpow_neg,
      Finset.prod_inv_distrib]
    rw [mul_comm, inv_mul_cancel_right]
  · have b : (π ≫ fst _ _).left ≫ jFK (R := R) (FractionRing R) =
        (fst (TF (R := R) F) D.P.A).left ≫ jFK (R := R) F := by
      rw [p₁, hj]; exact Category.comp_id _
    have e := (FamPull.famFE_iff hG t f ht).1 H mu α _ (𝟙 _) y J hJ
    rw [sval_pullMulSec _ _ _ _ _ y hJ, (gen_fe (D := D) (F := FractionRing R) hG k mu α).2 u hu hc _ π y J hJ,
      FamPull.val_feUnit k mu α π hJ, ← SectionScalarValuation.secScal_sval (hs _) _ y hJ, ← SectionScalarValuation.secScal_sval (hs _) _ y hJ,
      FamPull.comp_trF, ← Over.comp_left, p₂, b]
    simp only [Category.id_comp] at e
    exact e
end GlobalTheory.UnifDescent
