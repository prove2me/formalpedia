-- Prove2me | solution 1 for GlobalTheory.CompIdem.exists_rational_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:15:34.331912+00:00
-- url     : https://prove2.me/submissions/ffbe1a85-3521-410d-8913-0f26309dfd17

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfRatPoint
import Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBase
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Theorems.hex_d8.hex_31.Thm_GlobalTheory_CompIdem_exists_descent
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KeyGalDesc_exists_descent
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.CompIdem
namespace GlobalTheory.CompIdem
theorem _root_.solution {K : IntermediateField ℚ ℂ} (hKL : K ≤ algebraicClosure ℚ ℂ) {X : Scheme.{0}}
    (s : X ⟶ Sp K) [LocallyOfFiniteType s] [QuasiCompact s] :
    ∃ S : Finset ℂ, (∀ z ∈ S, z ∈ algebraicClosure ℚ ℂ) ∧
      ∀ (F : IntermediateField ℚ ℂ) (hK : K ≤ F), F ≤ algebraicClosure ℚ ℂ → (∀ z ∈ S, z ∈ F) →
      ∀ z : ↥(pullback s (spMap (IntermediateField.inclusion hK).toRingHom)),
        ∃ r : Sp F ⟶ pullback s (spMap (IntermediateField.inclusion hK).toRingHom),
          r ≫ pullback.snd _ _ = 𝟙 _ ∧ z ∈ connectedComponent (r (IsLocalRing.closedPoint F)) := by
  classical
  let L := algebraicClosure ℚ ℂ
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  let Z := pullback s (spMap (IntermediateField.inclusion hKL).toRingHom)
  let g : Z ⟶ Sp L := pullback.snd _ _
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Z := {}
  have := LocallyOfFiniteType.jacobsonSpace g
  have : Finite (irreducibleComponents Z) := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  have := Fintype.ofFinite (irreducibleComponents Z)
  have h1 : ∀ C : irreducibleComponents Z, ∃ x : Sp L ⟶ Z, x ≫ g = 𝟙 _ ∧ x (IsLocalRing.closedPoint L) ∈ C.1 := by
    intro C
    obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints (C.2.1 : IsIrreducible C.1).nonempty
      (isClosed_of_mem_irreducibleComponents _ C.2).isLocallyClosed
    exact ⟨pointOfClosedPoint g x hc, pointOfClosedPoint_comp g x hc,
      (congrArg (· ∈ C.1) (pointOfClosedPoint_apply g x hc _)).mpr hx⟩
  choose x hx hxC using h1
  have h2 := fun C => exists_descent hKL s (x C ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx C, Category.id_comp])
  choose S hS hSF using h2
  refine ⟨Finset.univ.biUnion S, ?_, fun F hK hL hF z => ?_⟩
  · intro z hz
    obtain ⟨C, -, h⟩ := Finset.mem_biUnion.1 hz
    exact hS C z h
  have hcomp : spMap (IntermediateField.inclusion hL).toRingHom ≫ spMap (IntermediateField.inclusion hK).toRingHom =
      spMap (IntermediateField.inclusion hKL).toRingHom := by
    rw [spMap_comp]; rfl
  let π : Z ⟶ pullback s (spMap (IntermediateField.inclusion hK).toRingHom) :=
    pullback.lift (pullback.fst _ _) (g ≫ spMap (IntermediateField.inclusion hL).toRingHom)
      (by rw [Category.assoc, hcomp, pullback.condition])
  have hπ : IsPullback π g (pullback.snd _ _) (spMap (IntermediateField.inclusion hL).toRingHom) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (v₁₃ := s)
      (h₂₂ := spMap (IntermediateField.inclusion hK).toRingHom) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hcomp]
    exact IsPullback.of_hasPullback _ _
  have hy : Surjective (spMap (IntermediateField.inclusion hL).toRingHom) :=
    ⟨fun a => ⟨Classical.arbitrary _, Subsingleton.elim (α := PrimeSpectrum F) _ _⟩⟩
  have hs : Surjective π := MorphismProperty.of_isPullback hπ.flip hy
  obtain ⟨w, rfl⟩ := π.surjective z
  let C : irreducibleComponents Z := ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  obtain ⟨x', hx1, hx2⟩ := hSF C F hK hL fun z hz => hF z (Finset.mem_biUnion.2 ⟨C, Finset.mem_univ _, hz⟩)
  let r : Sp F ⟶ pullback s (spMap (IntermediateField.inclusion hK).toRingHom) :=
    pullback.lift x' (𝟙 _) (by rw [hx1, Category.id_comp])
  have hr : spMap (IntermediateField.inclusion hL).toRingHom ≫ r = x C ≫ π := by
    apply pullback.hom_ext
    · simp only [r, π, Category.assoc, pullback.lift_fst, hx2]
    · simp only [r, π, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, hx C, Category.id_comp]
  refine ⟨r, pullback.lift_snd _ _ _, ?_⟩
  have e : r (IsLocalRing.closedPoint F) = π (x C (IsLocalRing.closedPoint L)) := by
    have e1 : r (spMap (IntermediateField.inclusion hL).toRingHom (IsLocalRing.closedPoint L)) =
        π (x C (IsLocalRing.closedPoint L)) := congrArg (fun f : Sp L ⟶ _ => f (IsLocalRing.closedPoint L)) hr
    rw [← e1]
    congr 1
    exact Subsingleton.elim (α := PrimeSpectrum F) _ _
  rw [e]
  exact ((isIrreducible_irreducibleComponent (x := w)).isConnected.isPreconnected.image _
    π.continuous.continuousOn).subset_connectedComponent ⟨_, hxC C, rfl⟩ ⟨w, mem_irreducibleComponent, rfl⟩
end GlobalTheory.CompIdem
