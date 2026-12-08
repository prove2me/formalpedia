-- Prove2me | solution 2 for GlobalTheory.OneBasis.exists_isFrame_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:20:45.366021+00:00
-- url     : https://prove2.me/submissions/79c3b8bd-e78d-4a8a-b62f-a261adfe3e3b

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDetStatement
import Definitions.hex_32.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPlaceCentredClosedPointDetectsUnitsStatement
import Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalExtContainingAlgebraicElementsStatement
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ShortestRepresentativesFormSumDependsOnLatticeStatement
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfFormStatement
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocusStatement
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIsoStatement
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedPolarisedFibreAtFieldPointStatement
import Definitions.hex_8c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaBasisAfterEveryFieldExtensionStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibreStatement
import Definitions.hex_be.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidifiedBundleTwoPullbacksCompareStatement
import Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValuedStatement
import Definitions.hex_32.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtensionStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisRecombinationInvertibleMatrixTraitStatement
import Definitions.hex_08.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianValueTableMapsUnderBaseChangeStatement
import Definitions.hex_5a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasisStatement
import Definitions.hex_07.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamiliesStatement
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeIffOfFinite
import Theorems.hex_d8.hex_a1.Thm_GlobalTheory_OneBasis_near_of_unif
import Theorems.hex_ca.hex_33.Thm_GlobalTheory_OneBasis_exists_odd_prime_unit
import Theorems.hex_31.hex_4a.Thm_GlobalTheory_OneBasis_exists_fraction_map
import Theorems.hex_e8.hex_19.Thm_GlobalTheory_OneBasis_exists_closure_map
import Theorems.hex_47.hex_ea.Thm_GlobalTheory_OneBasis_mem_range_iff_of_finite
import Theorems.hex_e9.hex_46.Thm_GlobalTheory_OneBasis_exists_unit_matrix
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_65.hex_fc.Thm_GlobalTheory_IntegralJets_one_le_pow
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9e.hex_14.Thm_GlobalTheory_T_arcData_psi_valuation_eq_half_form
import Theorems.hex_63.hex_5e.Thm_GlobalTheory_T_exists_basis_recombination_invertible_matrix_trait
import Theorems.hex_1e.hex_db.Thm_GlobalTheory_T_exists_finite_normal_ext_containing_algebraic_elements
import Theorems.hex_2a.hex_23.Thm_GlobalTheory_T_exists_global_matrix_eq_unit_det_mul_local
import Theorems.hex_91.hex_58.Thm_GlobalTheory_T_exists_place_centred_closed_point_detects_units
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_T_exists_rigidified_polarised_fibre_at_field_point
import Theorems.hex_23.hex_1a.Thm_GlobalTheory_T_exists_thetaBasis_after_every_field_extension
import Theorems.hex_36.hex_49.Thm_GlobalTheory_T_exists_uniformisation_trivial_torus_abelianLocus
import Theorems.hex_87.hex_a6.Thm_GlobalTheory_T_model_trait_extension_polarised_flat_bundleIso
import Theorems.hex_b5.hex_99.Thm_GlobalTheory_T_sectionPower_calculus_geometric_fibre
import Theorems.hex_27.hex_a7.Thm_GlobalTheory_T_shortestRepresentatives_form_sum_depends_on_lattice
import Theorems.hex_dd.hex_dd.Thm_GlobalTheory_T_thetaTable_algClosed_complete_singleValued
import Theorems.hex_52.hex_a6.Thm_GlobalTheory_T_trait_sectionBasis_descends_finite_dvr_extension
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e6.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_one_le_pow
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis
namespace GlobalTheory.OneBasis
theorem _root_.solution : GlobalTheory.Ex.HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c), Function.Injective g → g.Finite → IsIntegrallyClosed R₁ → GlobalTheory.LN.TraitData Y a g y₁ → RealAt Y a g y₁ → (∃ θ, GlobalTheory.LN.IsFrame Y.t.G Y.t.PP.L 1 (y₁ ≫ Y.j) (fun _ : Fin 1 => θ)) → ∀ m : ℕ, Odd m → IsUnit (m : O') → ∃ (R₂ : Type) (_ : CommRing R₂) (_ : IsDomain R₂) (h : R₁ →+* R₂) (h' : FractionRing R₁ →+* FractionRing R₂), Function.Injective h ∧ h.Finite ∧ IsIntegrallyClosed R₂ ∧ (∀ r, h' (algebraMap R₁ _ r) = algebraMap R₂ _ (h r)) ∧ ∃ (n : ℕ) (f : Fin n → _), GlobalTheory.LN.IsFrame Y.t.G Y.t.PP.L (m ^ 2) ((spMap h' ≫ y₁) ≫ Y.j) f := by
  intro hV _ hU _ _ _ _ E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ₀ a hB R₁ _ _ g y₁ hg hgf hn hT _ ⟨θ, hθ⟩ m hm hmu
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨R₁, inferInstance, inferInstance, RingHom.id _, RingHom.id _, Function.injective_id, RingHom.Finite.id _, hn,
      fun _ => rfl, ?_⟩
    have e : spMap (RingHom.id (FractionRing R₁)) ≫ y₁ = y₁ := by
      rw [show spMap (RingHom.id (FractionRing R₁)) = 𝟙 _ from Spec.map_id _, Category.id_comp]
    rw [e]
    exact ⟨1, _, hθ⟩
  have h3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hL := hV.1
  have hO' : IsLocalRing O' ∧ IsNoetherianRing O' := by
    rcases hB with ⟨h, -⟩ | ⟨h, -⟩
    · letI := h.toField; exact ⟨inferInstance, inferInstance⟩
    · exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hO'
  obtain ⟨n, hnp, hno, hnu⟩ := exists_odd_prime_unit O'
  have : CharZero R₁ := ((g.comp (PowerSeries.C (R := O'))).charZero_iff (hg.comp PowerSeries.C_injective)).1 inferInstance
  have : IsNoetherianRing R₁ := by
    letI := g.toAlgebra
    have : Module.Finite (PowerSeries O') R₁ := hgf
    exact IsNoetherianRing.of_finite (PowerSeries O') R₁
  obtain ⟨x₁, x₂, x₃, x₄⟩ := GlobalTheory.T.model_trait_extension_polarised_flat_bundleIso E H D l Xo c _ _ Y
  have hL₀ := Y.t.PP.isLB
  obtain ⟨A, φA, w, ρ, hA⟩ := GlobalTheory.T.exists_rigidified_polarised_fibre_at_field_point hL.1 hL.2.1 E H _ Y.t _ _ (x₂ _ y₁)
  obtain ⟨r, τ, hτ⟩ := GlobalTheory.T.exists_thetaBasis_after_every_field_extension hL.1 hL.2.1 _ Y.t.G _ hL₀ _ _ A φA w hA.1 hA.2.1 (m ^ 2) hm2
  let K := AlgebraicClosure (FractionRing R₁)
  have cal := GlobalTheory.T.sectionPower_calculus_geometric_fibre _ Y.t.G _ hL₀ R₁ _ A φA w hA.1 hA.2.1 K
  obtain ⟨θK, hθK, -⟩ := (cal 1).1 (Over.mk (y₁ ≫ Y.j)) (jFK (R := R₁) K) rfl θ
  choose τK hτK _ using fun i => (cal (m ^ 2)).1 (Over.mk (y₁ ≫ Y.j)) (jFK (R := R₁) K) rfl (τ i)
  have hfull := (GlobalTheory.T.thetaTable_algClosed_complete_singleValued hL R₁ A K ρ hA.2.2.1 m n r hm hno θK τK
    ((cal (m ^ 2)).2.2 _ _ (algebraMap _ K) rfl r τ τK hτ hτK)).1
  obtain ⟨d, C, hd, hnum⟩ := GlobalTheory.T.shortestRepresentatives_form_sum_depends_on_lattice a.D₀.X (fun y => a.be y y / 2) (m ^ 2) r hm2 fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · exact Int.ediv_nonneg (a.be_pos y hy).le (by norm_num)
  let κ : K := algebraMap (FractionRing R₁) K (algebraMap R₁ _ (g PowerSeries.X)) ^ C
  have key : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ (φ : R₁ →+* W)
      (gam : FractionRing R₁ →+* FractionRing W), (∀ r, gam (algebraMap R₁ _ r) = algebraMap W _ (φ r)) →
      ∀ (χ : Sp W ⟶ Y.X), spMap gam ≫ y₁ ≫ Y.j = jK W ≫ χ →
      ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (io : W →+* V)
        (io' : FractionRing W →+* FractionRing V) (h : spMap (io'.comp gam) ≫ y₁ ≫ Y.j = jK V ≫ spMap io ≫ χ)
        (B : Matrix (Fin r) (Fin r) (FractionRing V)) (O : ValuationSubring (AlgebraicClosure (FractionRing V))),
        io.Finite ∧ (∀ y, io' (algebraMap W _ y) = algebraMap V _ (io y)) ∧
        BasisBy Y.t.G Y.t.PP.L (m ^ 2) (y₁ ≫ Y.j) (io'.comp gam) (spMap io ≫ χ) h τ B ∧
        (∀ y, algebraMap (FractionRing V) _ y ∈ O ↔ y ∈ Set.range (algebraMap V (FractionRing V))) ∧
        ∀ σ : K →+* AlgebraicClosure (FractionRing V),
          (∀ y, σ (algebraMap (FractionRing R₁) K y) = algebraMap (FractionRing V) _ (io' (gam y))) →
          ∃ T', (tab ρ m θK τK).Near (m ^ 2) n d κ σ O T' (B.map (algebraMap _ _)) := by
    intro W _ _ _ hW φ gam hgam χ h
    have hφ : Function.Injective φ := fun s t e => IsFractionRing.injective R₁ (FractionRing R₁)
      (gam.injective (by rw [hgam, hgam, e]))
    have step : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (io : W →+* V)
        (t : SAB H (Sp V)) (_ : SABMap t Y.t (spMap io ≫ χ)) (P : PELUnif (maximalIdeal V) t),
        CDvr V ∧ Function.Injective io ∧ io.Finite ∧
        ∀ (ϖ : V) (Q : P.D.toPre.X → ℤ) (e : ℕ), Irreducible ϖ → QForm.IsQ P.D.toPre ϖ Q →
          HasVal ϖ (algebraMap V (FractionRing V) (io (φ (g PowerSeries.X)))) e →
          ∀ (cls : Fin r → P.D.toPre.X) (mu : ℕ), Adapted (m ^ 2) Q cls mu →
          (d : ℤ) * ∑ i, Q (cls i) = C * e * (m ^ 2 : ℕ) := by
      obtain ⟨g₁, g₂⟩ := hT.2 W hW φ gam hgam χ h
      by_cases hu : IsUnit (φ (g PowerSeries.X))
      · have := hW.1
        have e : spMap (RingHom.id W) ≫ χ = χ := by
          rw [show spMap (RingHom.id W) = 𝟙 _ from Spec.map_id _, Category.id_comp]
        obtain ⟨t, mt, P, hP⟩ := GlobalTheory.T.exists_uniformisation_trivial_torus_abelianLocus hL hU E H D l Xo c _ _ Y W hW χ (spMap gam ≫ y₁)
          ((Category.assoc _ _ _).trans h) (g₁ hu)
        refine ⟨W, inferInstance, inferInstance, inferInstance, RingHom.id W, t, e.symm ▸ mt, P, hW, Function.injective_id,
          RingHom.Finite.id _, fun ϖ Q e hϖ hQ he cls mu _ => ?_⟩
        obtain ⟨u, hu⟩ := hu
        have e₀ : (e : ℤ) = 0 := hasVal_unique hϖ he ⟨u, by simp [hu]⟩
        have : ∀ i, Q (cls i) = 0 := fun i => by rw [Subsingleton.elim (cls i) 0]; exact QForm.Q_zero hϖ P.D hQ
        simp [this, e₀]
      · obtain ⟨V, _, _, _, io, hV', hi, hf, hd⟩ := g₂ hu
        have := hV'.1
        obtain ⟨t, mt, P, ε, hP⟩ := GlobalTheory.T.arcData_psi_valuation_eq_half_form E H D l Xo c _ _ Y O' b a V _ _ _
          (hi.comp (hφ.comp (hg.comp PowerSeries.C_injective))) hd
        refine ⟨V, inferInstance, inferInstance, inferInstance, io, t, mt, P, hV', hi, hf,
          fun ϖ Q e hϖ hQ he cls mu hcls => hnum _ Q ε e (Nat.pos_of_ne_zero ?_) (hP ϖ Q e hϖ hQ he) cls mu hcls⟩
        rintro rfl
        obtain ⟨u, hu'⟩ := he
        have : IsLocalHom io := hf.to_isIntegral.isLocalHom hi
        refine hu (isUnit_of_map_unit io _ ?_)
        rw [IsFractionRing.injective V (FractionRing V) (hu'.trans (by simp) : _ = algebraMap V _ (u : V))]
        exact u.isUnit
    obtain ⟨V, _, _, _, io, t, mt, P, hV', hi, hf, hidx⟩ := step
    obtain ⟨io', hio⟩ := exists_fraction_map hi
    have h' : spMap (io'.comp gam) ≫ y₁ ≫ Y.j = jK V ≫ spMap io ≫ χ := by
      have e₁ : spMap (io'.comp gam) = spMap io' ≫ spMap gam := Spec.map_comp _ _
      have e₂ : spMap io' ≫ jK W = jK V ≫ spMap io := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg (fun q => spMap q) (RingHom.ext hio)
      rw [e₁, Category.assoc, h, ← Category.assoc, e₂, Category.assoc]
    have hc : ∀ s, (io'.comp gam) (algebraMap R₁ _ s) = algebraMap V _ ((io.comp φ) s) := fun s => by
      simp [hgam, hio]
    have := hV'.2.2
    obtain ⟨ω, hω⟩ := x₄ _ t _ mt P.U.LG P.bundle
    have unit : ∀ k : ℕ, IsUnit (k : O') → IsUnit (k : V) := fun k hk => by
      simpa using hk.map (io.comp (φ.comp (g.comp (PowerSeries.C (R := O')))))
    obtain ⟨B, O, b₁, b₂, b₃⟩ := near_of_unif (d := d) (C := C) hV hL₀ hA hm h3 hnp hno hτ hθK hτK hV'.2.1 (unit m hmu)
      (unit n hnu) (io'.comp gam) h' (hθ V hV' (io.comp φ) _ hc _ h') t.semi P.U hω
      (u := io (φ (g PowerSeries.X))) ((map_ne_zero_iff _ hi).2 ((map_ne_zero_iff _ hφ).2
        ((map_ne_zero_iff _ hg).2 PowerSeries.X_ne_zero))) (hc _) hidx
    exact ⟨V, inferInstance, inferInstance, inferInstance, io, io', h', B, O, hf, hio, b₁, b₂, b₃⟩
  let PP : Set (ValuationSubring K) := {S | (∀ s : R₁, algebraMap (FractionRing R₁) K (algebraMap R₁ _ s) ∈ S) ∧
    ∃ (K' : Type) (_ : Field K') (σ : K →+* K') (O : ValuationSubring K') (T' : Tab K' r) (B : Matrix (Fin r) (Fin r) K'),
      O.comap σ = S ∧ (tab ρ m θK τK).Near (m ^ 2) n d κ σ O T' B}
  obtain ⟨S₀, hS₀, hunit⟩ := GlobalTheory.T.exists_place_centred_closed_point_detects_units O' ϖ₀ hB R₁ g hg hgf PP (fun S hS => hS.1) (by
    intro W _ _ _ hW φ gam hgam σ hσ
    have := hW.1
    obtain ⟨χ, hχ⟩ := x₁ W (spMap gam ≫ y₁ ≫ Y.j) (spMap φ ≫ spMap g ≫ spMap (PowerSeries.C (R := O')) ≫ spMap b) (by
      have e₂ : spMap gam ≫ jK R₁ = jK W ≫ spMap φ := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg (fun q => spMap q) (RingHom.ext hgam)
      simp only [Category.assoc]
      rw [hT.1, ← Category.assoc, e₂, Category.assoc])
    obtain ⟨V, _, _, _, io, io', -, B, O, hf, hio, -, b₂, b₃⟩ := key W hW φ gam hgam χ hχ
    obtain ⟨i₀, hi₀⟩ := exists_closure_map ((algebraMap (FractionRing V) (AlgebraicClosure (FractionRing V))).comp io')
    replace hi₀ : ∀ y, i₀ (algebraMap (FractionRing W) _ y) = algebraMap (FractionRing V) _ (io' y) := hi₀
    have mem : ∀ x (y : FractionRing W), σ x = algebraMap (FractionRing W) _ y →
        (x ∈ O.comap (i₀.comp σ) ↔ y ∈ Set.range (algebraMap W (FractionRing W))) := fun x y e => by
      rw [ValuationSubring.mem_comap, RingHom.comp_apply, e, hi₀, b₂, mem_range_iff_of_finite hf hio]
    obtain ⟨T', hT'⟩ := b₃ (i₀.comp σ) fun y => by rw [RingHom.comp_apply, hσ, hi₀]
    exact ⟨_, ⟨fun s => (mem _ _ (hσ _)).2 ⟨φ s, (hgam s).symm⟩, _, _, _, O, T', _, rfl, hT'⟩, mem⟩)
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.exists_global_matrix_eq_unit_det_mul_local K r (tab ρ m θK τK) (m ^ 2) n d κ PP S₀ hm2 hnp.one_le hd hS₀ hfull (fun S hS => hS.2) hunit
  obtain ⟨R₂, _, _, h, h', j, Φ₂, f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := GlobalTheory.T.exists_finite_normal_ext_containing_algebraic_elements R₁ hn (Fin r × Fin r) (fun p => Φ p.1 p.2)
  obtain ⟨f, hf⟩ := GlobalTheory.T.exists_basis_recombination_invertible_matrix_trait _ Y.t.G _ hL₀ (m ^ 2) _ _ (y₁ ≫ Y.j) h' ((spMap h' ≫ y₁) ≫ Y.j) (Category.assoc _ _ _).symm r τ
    (Matrix.of fun i k => Φ₂ (i, k))
  refine ⟨R₂, inferInstance, inferInstance, h, h', f₁, f₂, f₃, f₄, r, f, fun W _ _ _ hW φ gam hgam χ hχ => ?_⟩
  have := hW.1
  have sp : ∀ {K₁ K₂ K₃ : Type} [Field K₁] [Field K₂] [Field K₃] (p : K₁ →+* K₂) (q : K₂ →+* K₃),
      spMap (q.comp p) = spMap q ≫ spMap p := fun p q => Spec.map_comp _ _
  obtain ⟨V, _, _, _, io, io', hh, B, O, hfin, hio, b₁, b₂, b₃⟩ := key W hW (φ.comp h) (gam.comp h')
    (fun s => by simp [f₄, hgam]) χ (by rw [← hχ, sp]; simp only [Category.assoc])
  obtain ⟨σ, hσ⟩ := f₇ (AlgebraicClosure (FractionRing V)) ((algebraMap (FractionRing V) _).comp (io'.comp gam))
  have hσ' : ∀ y, σ (algebraMap (FractionRing R₁) K y) = algebraMap (FractionRing V) _ (io' ((gam.comp h') y)) := fun y => by
    rw [← f₅, hσ]; rfl
  obtain ⟨T', hT'⟩ := b₃ σ hσ'
  obtain ⟨U, hU₁, hU₂⟩ := hΦ _ σ O T' _ ⟨fun s => by
    rw [ValuationSubring.mem_comap, hσ', b₂]
    exact ⟨io (φ (h s)), by simp [f₄, hgam, hio]⟩, _, _, σ, O, T', _, rfl, hT'⟩ hT'
  obtain ⟨U₀, u₁, u₂⟩ := exists_unit_matrix b₂ (Φ := (Matrix.of fun i k => Φ₂ (i, k)).map (io'.comp gam)) hT'.2.2.1 hU₁
    (Eq.trans (Matrix.ext fun i k => ((congrArg σ (f₆ (i, k))).symm.trans (hσ _)).symm) hU₂)
  have h₂ : spMap (io'.comp gam) ≫ (spMap h' ≫ y₁) ≫ Y.j = jK V ≫ spMap io ≫ χ := by
    rw [← hh, sp, sp, sp]; simp only [Category.assoc]
  exact GlobalTheory.T.trait_sectionBasis_descends_finite_dvr_extension _ Y.t.G _ x₃ hL₀ _ _ _ W V io io' hfin hio gam χ hχ h₂ r f
    (hf V (io'.comp gam) _ hh h₂ B U₀ b₁ u₁ u₂)
end GlobalTheory.OneBasis
