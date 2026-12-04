-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootGram.norm_against_root_metrics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:33:08.025417+00:00
-- url     : https://prove2.me/submissions/0ca238d7-3da7-4cb3-89c0-5a4940e27d04

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_e4.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPointStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_cb.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimensionStatement
import Definitions.hex_ca.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTrdegFormulaStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_5d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSection
import Theorems.hex_1f.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_sum_log_sqrt_leadMinor
import Theorems.hex_87.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_prod_roots
import Theorems.hex_4d.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_exists_val_of_secNorm
import Theorems.hex_66.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_degree_eq_sum
import Theorems.hex_0d.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_val_ne_zero_of_rank_zero
import Theorems.hex_7f.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_exists_flag_frame
import Theorems.hex_a0.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_exists_doubled
import Theorems.hex_75.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_wedge_doubled
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_96.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_zpow
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_coordsAt_smul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_8c.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_zpow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_PairingLevels_Rep_zpow
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8a.hex_17.Thm_GlobalTheory_T_hodge_cpt_interior_generic
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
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
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.jacAlt_apply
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootGram
namespace GlobalTheory.CompanionTheory.Ar.RootGram
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) [NumberField c.F] (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω) (hx : CMType H × Fin (D.p + D.q) → HermLine J) (A : HermLine J) (τ : CMType H) (t₀ : ℝ) (c₁ : Ω) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (w : (Σ k, J k) → ℂ), Fl.RootLines xdeg e → (∀ r, Fl.IsHodgeLine r (e r) (hx r)) → A.a = ∑ i, xdeg (τ, i) → (∀ w' : (Σ k, J k) → ℂ, CoordsAt 𝔐.ξ y z w' → A.h w' = ∏ i, (hx (τ, i)).h w') → CoordsAt 𝔐.ξ y z w → 𝔐.Interior z → c₁ ≠ 0 → (∀ (hc : genPt 𝔐.ξ ⤳ centre z) (bp : Fin D.p → 𝔐.Li) (bq : Fin D.q → 𝔐.Li) (Γ : Matrix (Fin D.p) (Fin D.p) ℂ) (Δ : Matrix (Fin D.q) (Fin D.q) ℂ) (α κ : Ω) (u : ℂ), (𝔐.V (.inl τ)).IsFrameAt bp ⟨centre z, hc⟩ → (𝔐.V (.inr τ)).IsFrameAt bq ⟨centre z, hc⟩ → 𝔐.M.GramAt 𝔐.t.PP.L z bp Γ → 𝔐.M.GramAt 𝔐.t.PP.L z bq Δ → Γ.PosDef → Δ.PosDef → (exteriorPower.ιMulti Ω _ (Fl.b (.inl τ))) = α • exteriorPower.ιMulti Ω _ bp → (exteriorPower.ιMulti Ω _ (Fl.b (.inr τ))) = κ • exteriorPower.ιMulti Ω _ bq → ValAt 𝔐.ξ z (c₁ * α / κ) u → Real.log ‖u‖ + (Real.log ‖Γ.det‖ - Real.log ‖Δ.det‖) / 2 = t₀) → ∀ (cc : (k : K) → J k) (u : ℂ), (∀ k, w ⟨k, cc k⟩ ≠ 0) → ValAt 𝔐.ξ z (c₁ / ((∏ k, y ⟨k, cc k⟩ ^ A.a k) * ∏ i, e (τ, i))) u → ‖u‖ * ∏ k, ‖w ⟨k, cc k⟩‖ ^ A.a k = Real.exp t₀ * A.h w := by
  intro E _ _ _ H D l Xo c _ Y S Ω _ K _ J _ y 𝔐 Fl xdeg e hx A τ t₀ c₁ z w hroot hhod hAa hAh hw hint hc₁ hfr cc u hcc hu
  have hβ : Function.Injective (algebraMap (𝓞 c.F) c.F) := RingOfIntegers.coe_injective
  obtain ⟨-, -, hchar, -⟩ := GlobalTheory.T.hodge_cpt_interior_generic E H D l Xo c _ _ Y S Ω K J y 𝔐 hβ
  have hgen : genPt 𝔐.ξ ⤳ centre z := 𝔐.all _
  choose b Γ t hbf hbG hbP ht hbw hbn using fun s => exists_flag_frame Fl hint s
  let ν : ∀ s, Fin (labelRk D s) → ℝ := fun s k => Real.sqrt (leadMinor (Γ s) ((k : ℕ) + 1) / leadMinor (Γ s) k)
  let T : Fin (D.p + D.q) → Ω := fun i =>
    t (HodgeCpt.rootIdx D (τ, i)).1 (HodgeCpt.rootIdx D (τ, i)).2 ^ HodgeCpt.rootSgn D (τ, i)
  let N : Fin (D.p + D.q) → ℝ := fun i =>
    ν (HodgeCpt.rootIdx D (τ, i)).1 (HodgeCpt.rootIdx D (τ, i)).2 ^ HodgeCpt.rootSgn D (τ, i)
  have hν : ∀ s k, 0 < ν s k := fun s k => (hbn s k).pos
  have hS : ∀ i, SecNorm 𝔐.ξ y (hx (τ, i)) (e (τ, i)) z w (T i) (N i) := fun i =>
    hhod (τ, i) z w hw hint _ _ (hbn _ _)
  have hN : ∀ i, 0 < N i := fun i => zpow_pos (hν _ _) _
  have hA : A.a = ∑ i, (hx (τ, i)).a := degree_eq_sum (w := w) (fun i => hx (τ, i)) A (fun k => ⟨cc k, hcc k⟩)
    fun c' hc' => hAh _ (RootHt.ArchB.coordsAt_smul c' hc' hw)
  obtain ⟨u', hu', hnorm⟩ := exists_val_of_secNorm (fun i => hx (τ, i)) (fun i => e (τ, i)) T N A hN hS hA (hAh w hw) hw
    hgen c₁ cc hcc u hu
  obtain ⟨P, hPdef⟩ : ∃ P : Ω, P = ∏ k : Fin (labelRk D (.inl τ)), t (.inl τ) k := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Ω, Q = ∏ j : Fin (labelRk D (.inr τ)), t (.inr τ) j := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := hPdef ▸ Finset.prod_ne_zero_iff.2 fun k _ => ht (.inl τ) k
  have hQ0 : Q ≠ 0 := hQdef ▸ Finset.prod_ne_zero_iff.2 fun k _ => ht (.inr τ) k
  have hPT : ∏ i, T i = P * Q⁻¹ := by
    have h1 := prod_roots D τ (fun x n => t x.1 x.2 ^ n)
    have e1 : (∏ k : Fin (labelRk D (.inl τ)), t (.inl τ) k ^ (1 : ℤ)) = P := by
      rw [hPdef]
      simp only [zpow_one]
    have e2 : (∏ j : Fin (labelRk D (.inr τ)), t (.inr τ) j ^ (-1 : ℤ)) = Q⁻¹ := by
      rw [hQdef, ← Finset.prod_inv_distrib]
      simp only [zpow_neg_one]
    rw [← e1, ← e2]
    exact h1
  have hPN : ∏ i, N i = (∏ k : Fin (labelRk D (.inl τ)), ν (.inl τ) k) *
      (∏ j : Fin (labelRk D (.inr τ)), ν (.inr τ) j)⁻¹ := by
    have h1 := prod_roots D τ (fun x n => ν x.1 x.2 ^ n)
    have e1 : (∏ k : Fin (labelRk D (.inl τ)), ν (.inl τ) k ^ (1 : ℤ)) = ∏ k, ν (.inl τ) k := by
      simp only [zpow_one]
    have e2 : (∏ j : Fin (labelRk D (.inr τ)), ν (.inr τ) j ^ (-1 : ℤ)) = (∏ j, ν (.inr τ) j)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp only [zpow_neg_one]
    rw [← e1, ← e2]
    exact h1
  have hval : ValAt 𝔐.ξ z (c₁ * P⁻¹ / Q⁻¹) u' := by
    have e1 : c₁ * P⁻¹ / Q⁻¹ = c₁ / ∏ i, T i := by
      rw [hPT]
      field_simp
    rw [e1]
    exact hu'
  have hw1 : exteriorPower.ιMulti Ω _ (Fl.b (.inl τ)) = P⁻¹ • exteriorPower.ιMulti Ω _ (b (.inl τ)) := by
    rw [hbw, ← hPdef, smul_smul, inv_mul_cancel₀ hP0, one_smul]
  have hw2 : exteriorPower.ιMulti Ω _ (Fl.b (.inr τ)) = Q⁻¹ • exteriorPower.ιMulti Ω _ (b (.inr τ)) := by
    rw [hbw, ← hQdef, smul_smul, inv_mul_cancel₀ hQ0, one_smul]
  have heq : Real.log ‖u'‖ + (Real.log ‖(Γ (.inl τ)).det‖ - Real.log ‖(Γ (.inr τ)).det‖) / 2 = t₀ :=
    hfr hgen (b (.inl τ)) (b (.inr τ)) (Γ (.inl τ)) (Γ (.inr τ)) P⁻¹ Q⁻¹ u' (hbf _) (hbf _) (hbG _) (hbG _)
      (hbP _) (hbP _) hw1 hw2 hval
  have v2 : ValAt 𝔐.ξ z (2 : Ω) (2 : ℂ) := ⟨hgen, 2, map_ofNat _ 2, map_ofNat _ 2⟩
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hu0 : u' ≠ 0 := by
    intro h0
    rw [h0] at hval heq
    rcases Nat.eq_zero_or_pos D.p with hp | hp
    · rcases Nat.eq_zero_or_pos D.q with hq | hq
      · exact val_ne_zero_of_rank_zero Fl hβ hp hq
          (div_ne_zero (mul_ne_zero hc₁ (inv_ne_zero hP0)) (inv_ne_zero hQ0)) hval rfl
      · obtain ⟨Γ', f', g', p', hlog⟩ := exists_doubled 𝔐 hint (.inr τ) (hbf _) (hbG _) (hbP _)
        have hv : ValAt 𝔐.ξ z (c₁ * P⁻¹ / (Q⁻¹ * 2 ^ (-(D.q : ℤ)))) 0 := by
          have h1 := CxVal.mul hval (CxVal.zpow v2 two_ne_zero (D.q : ℤ))
          rw [zero_mul] at h1
          convert h1 using 1
          rw [zpow_neg]
          field_simp
        have h2 : Real.log ‖(0 : ℂ)‖ + (Real.log ‖(Γ (.inl τ)).det‖ - Real.log ‖Γ'.det‖) / 2 = t₀ :=
          hfr hgen (b (.inl τ)) (fun k => (2 : Ω) • b (.inr τ) k) (Γ (.inl τ)) Γ' P⁻¹ (Q⁻¹ * 2 ^ (-(D.q : ℤ))) 0
            (hbf _) f' (hbG _) g' (hbP _) p' hw1 (wedge_doubled hw2) hv
        have h3 : (0 : ℝ) < (labelRk D (.inr τ) : ℝ) * Real.log 4 :=
          mul_pos (Nat.cast_pos.2 (show 0 < labelRk D (.inr τ) from hq)) hl4
        rw [hlog] at h2
        linarith
    · obtain ⟨Γ', f', g', p', hlog⟩ := exists_doubled 𝔐 hint (.inl τ) (hbf _) (hbG _) (hbP _)
      have hv : ValAt 𝔐.ξ z (c₁ * (P⁻¹ * 2 ^ (-(D.p : ℤ))) / Q⁻¹) 0 := by
        have h1 := CxVal.mul hval (CxVal.zpow v2 two_ne_zero (-(D.p : ℤ)))
        rw [zero_mul] at h1
        convert h1 using 1
        ring
      have h2 : Real.log ‖(0 : ℂ)‖ + (Real.log ‖Γ'.det‖ - Real.log ‖(Γ (.inr τ)).det‖) / 2 = t₀ :=
        hfr hgen (fun k => (2 : Ω) • b (.inl τ) k) (b (.inr τ)) Γ' (Γ (.inr τ)) (P⁻¹ * 2 ^ (-(D.p : ℤ))) Q⁻¹ 0
          f' (hbf _) g' (hbG _) p' (hbP _) (wedge_doubled hw1) hw2 hv
      have h3 : (0 : ℝ) < (labelRk D (.inl τ) : ℝ) * Real.log 4 :=
        mul_pos (Nat.cast_pos.2 (show 0 < labelRk D (.inl τ) from hp)) hl4
      rw [hlog] at h2
      linarith
  have hexp : ∀ s, (∏ k, ν s k) = Real.exp (Real.log ‖(Γ s).det‖ / 2) := fun s => by
    rw [← sum_log_sqrt_leadMinor (hbP s), Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => (Real.exp_log (hν s k)).symm
  have hfin : ‖u'‖ * ∏ i, N i = Real.exp t₀ := by
    rw [hPN, ← heq, Real.exp_add, Real.exp_log (norm_pos_iff.2 hu0), sub_div, Real.exp_sub]
    rw [hexp, hexp, div_eq_mul_inv]
    ring
  rw [hnorm, hfin]
end GlobalTheory.CompanionTheory.Ar.RootGram
