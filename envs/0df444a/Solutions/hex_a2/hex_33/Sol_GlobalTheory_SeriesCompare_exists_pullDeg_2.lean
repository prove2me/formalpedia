-- Prove2me | solution 2 for GlobalTheory.SeriesCompare.exists_pullDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:03:05.490587+00:00
-- url     : https://prove2.me/submissions/901c50de-ed42-4f07-a589-52b2b4ee2356

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralGauge
import Definitions.hex_ff.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumDHomDegenerationValuesFieldExtension
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_0a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphismStatement
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisedIsoCommutesFieldAutomorphismOfTorsionStatement
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoPolarisedAbelianSchemesDvrOfFieldExtensStatement
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvrStatement
import Definitions.hex_cc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvrStatement
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_d7.hex_11.Thm_GlobalTheory_SeriesCompare_exists_val
import Theorems.hex_3d.hex_9b.Thm_GlobalTheory_SeriesCompare_exists_pt
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_99.hex_2c.Thm_GlobalTheory_Ex_GtValues_exists_pt
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_Ex_GtValues_exists_val
import Theorems.hex_bf.hex_3c.Thm_GlobalTheory_Ex_QStr_root_over
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_SeriesCompare_qMap_iff
import Theorems.hex_bb.hex_61.Thm_GlobalTheory_T_existsUnique_descent_automorphism_invariant_morphism
import Theorems.hex_47.hex_1f.Thm_GlobalTheory_T_exists_iso_polarisedAbelianSchemes_dvr_of_fieldExtension
import Theorems.hex_73.hex_68.Thm_GlobalTheory_T_exists_pullbackDegeneration_of_values_iso_dvr
import Theorems.hex_61.hex_25.Thm_GlobalTheory_T_polarisedIso_commutes_fieldAutomorphism_of_torsion
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_TorusNil_exists_pt
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b5.hex_41.Thm_GlobalTheory_VVRank_natCast_ne_zero
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : GlobalTheory.LN.CDvr V) {D D' : DegPre V} (he : D.PsiEven)
  (hb : D.TauBimult) (he' : D'.PsiEven) (hb' : D'.TauBimult)
include hV he hb he' hb'
namespace GlobalTheory.SeriesCompare
theorem _root_.solution {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra (FractionRing V) C] {N N' : NumD C}
    (ν : NumOf D C N) (ν' : NumOf D' C N') (J : NumD.Iso N N') (hJ : GeoIso ν ν' J.toIso) {k : ℕ} (hk : 3 ≤ k)
    (hσ : ∀ (σ : C ≃ₐ[FractionRing V] C) (p pσ : QkPt D C k) (p' pσ' : QkPt D' C k) (q qσ : N.QT k) (qσ' : N'.QT k),
      QkExt (σ : C →+* C) p pσ → QkExt (σ : C →+* C) p' pσ' → ν.QPt p q → ν.QPt pσ qσ →
      ν'.QPt p' (qMap (TateInh.homOfIso J) k q) → ν'.QPt pσ' qσ' → N'.QEq (qMap (TateInh.homOfIso J) k qσ) qσ') :
    ∃ e : IsPullDeg (RingHom.id V) D D', ∀ (k : ℕ) (p : QkPt D C k) (p' : QkPt D' C k) (q : N.QT k),
      ν.QPt p q → ν'.QPt p' (qMap (TateInh.homOfIso J) k q) → Carries e p p' := by
  haveI := hV.1
  haveI := hV.2.2
  have hL := firstFiveLaws.1
  have hL2 := firstFiveLaws.2.1
  have hk0 : k ≠ 0 := by omega
  obtain ⟨φ, w, wv, g₁, g₂, g₃, g₄, g₅⟩ := hJ
  have pt : ∀ x, lift (𝟙 (TF (R := V) C)) (ν.eA x) ≫ φ.hom ≫ snd _ _ = ν'.eA (J.φ x) := fun x => by
    rw [← Category.assoc, g₃, lift_snd]
  have h1 : lift (𝟙 (TF (R := V) C)) (1 : TF (R := V) C ⟶ D.P.A) ≫ φ.hom ≫ snd _ _ = 1 := by
    have := pt 1
    rwa [map_one, map_one, map_one] at this
  have inv : ∀ (σ : C ≃ₐ[FractionRing V] C) (s : TF (R := V) C ⟶ TF (R := V) C), s.left = spMap (σ : C →+* C) →
      s ▷ D.P.A ≫ φ.hom ≫ snd _ _ = φ.hom ≫ snd _ _ := fun σ s hs => by
    have hf : (σ : C →+* C).comp (algebraMap (FractionRing V) C) = algebraMap (FractionRing V) C :=
      RingHom.ext σ.commutes
    haveI : IsIso s.left := by
      rw [hs]
      exact inferInstanceAs (IsIso (Spec.map σ.toRingEquiv.toCommRingCatIso.hom))
    haveI : IsIso ((Over.forget _).map s) := this
    haveI : IsIso s := isIso_of_reflects_iso s (Over.forget _)
    refine GlobalTheory.T.polarisedIso_commutes_fieldAutomorphism_of_torsion hL _ D.P D'.P C _ φ g₁ h1 ⟨w, g₂⟩ k hk (Nat.cast_ne_zero.2 hk0) (asIso s) fun x hx => ?_
    obtain ⟨b, rfl⟩ := ν.eA.surjective x
    obtain ⟨g, rfl, hg⟩ := QStr.root_over N hk0 1 b (ν.eA.injective (by rw [map_pow, hx]; exact (map_one _).symm))
    let q : N.QT k := ⟨(1, g), hg.trans N.io_zero.symm⟩
    obtain ⟨p, hp⟩ := exists_pt he hb ν q
    obtain ⟨p', hp'⟩ := exists_pt he' hb' ν' (qMap (TateInh.homOfIso J) k q)
    obtain ⟨pσ, hpσ⟩ := (TorusExt.existsUnique_qkExt hb _ hf p).exists
    obtain ⟨pσ', hpσ'⟩ := (TorusExt.existsUnique_qkExt hb' _ hf p').exists
    obtain ⟨qσ, hqσ⟩ := exists_val he hb ν pσ
    obtain ⟨qσ', hqσ'⟩ := exists_val he' hb' ν' pσ'
    obtain ⟨z, hz, hz'⟩ := hσ σ p pσ p' pσ' q qσ qσ' hpσ hpσ' hp hqσ hp' hqσ'
    have y₁ : qσ.1.1.toAdd = q.1.1.toAdd := ν.eX.injective (hqσ.1.trans (hpσ.1.trans hp.1.symm))
    have y₂ : qσ'.1.1.toAdd = J.e q.1.1.toAdd := ν'.eX.injective (hqσ'.1.trans (hpσ'.1.trans hp'.1.symm))
    have z0 : z = 0 := by
      have : J.e q.1.1.toAdd = J.e q.1.1.toAdd + k • z := y₂.symm.trans (hz.trans (congrArg (fun t => J.e t + k • z) y₁))
      rw [left_eq_add, ← natCast_zsmul] at this
      exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 hk0)
    rw [z0, NumD.io_zero, _root_.mul_one] at hz'
    have rb : ∀ r : N.QT k, (qMap (TateInh.homOfIso J) k r).1.2.b = J.φ r.1.2.b := fun r =>
      ((qMap_iff (TateInh.homOfIso J)).2 rfl).2.1
    have b₁ : s ≫ ν.eA g.b = ν.eA qσ.1.2.b :=
      Over.OverMorphism.ext (by rw [hqσ.2.1, hpσ.2.1, ← hp.2.1, Over.comp_left, hs])
    have b₂ : s ≫ ν'.eA (J.φ g.b) = ν'.eA qσ'.1.2.b :=
      Over.OverMorphism.ext (by rw [hqσ'.2.1, hpσ'.2.1, ← hp'.2.1, Over.comp_left, hs, rb])
    rw [asIso_hom, b₁, pt, pt, b₂, hz', rb]
  obtain ⟨g, hg, -⟩ := GlobalTheory.T.existsUnique_descent_automorphism_invariant_morphism (FractionRing V) C _ (jK V) D.P.A D'.P.A
    (haveI := D'.P.isAb.proper; inferInstance) (Over.homMk (jFK (R := V) C) rfl) rfl (φ.hom ≫ snd _ _) inv
  obtain ⟨Ψ, a₁, a₂, a₃⟩ := GlobalTheory.T.exists_iso_polarisedAbelianSchemes_dvr_of_fieldExtension hL hL2 V D.P D'.P C φ g₁ h1 ⟨w, g₂⟩ _ g hg
  obtain ⟨e, hc⟩ := GlobalTheory.T.exists_pullbackDegeneration_of_values_iso_dvr hL V D D' C N N' ν ν' J Ψ a₁ a₃ φ w g₁ a₂ g₂ g₃
    (fun x => (congrArg _ (g₄ 1).symm).trans ((g₅ x).trans (g₄ x)))
  exact ⟨e, fun k p p' q hq hq' => hc k p p' q _ hq hq' rfl ((qMap_iff (TateInh.homOfIso J)).2 rfl).2⟩
end GlobalTheory.SeriesCompare
