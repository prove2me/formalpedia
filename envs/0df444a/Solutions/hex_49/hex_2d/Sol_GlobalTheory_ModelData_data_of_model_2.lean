-- Prove2me | solution 2 for GlobalTheory.ModelData.data_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:50:07.08466+00:00
-- url     : https://prove2.me/submissions/0b65f261-2c83-4b0d-8617-b56cb984cc2b

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_18.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValuesStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_cb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBaseStatement
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositiveStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegraStatement
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeriesStatement
import Definitions.hex_bd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartsIsoLabelsOfThetaPointAndValuesStatement
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationRecognitionOfAbelianPartsIsoLabelsStatement
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_ef.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIsoStatement
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisationGeneratingSectionPullbackLocalBaseStatement
import Definitions.hex_5b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfStrictPullbackStatement
import Definitions.hex_02.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatchesStatement
import Definitions.hex_31.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwistedStatement
import Definitions.hex_4f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsProportionalSeriesMatchTorsioStatement
import Definitions.hex_66.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeveStatement
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationIsoCommInducedLabelMapsStatement
import Definitions.hex_98.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionIsometryValuesIsTorsionLabelSystemStatement
import Definitions.hex_f7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemTwistByCompatibleRootsStatement
import Definitions.hex_1e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionIsometryUniformisedModelStatement
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelSeriesEqUnitMulThetaPointStatement
import Definitions.hex_9c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNorm
import Theorems.hex_a0.hex_5a.Thm_GlobalTheory_ModelData_exists_twisted_pull
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_ModelData_eq_zero_of_nsmul
import Theorems.hex_45.hex_61.Thm_GlobalTheory_ModelData_local_of_arcBase
import Theorems.hex_e8.hex_b5.Thm_GlobalTheory_ModelData_exists_unitBall
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_Ex_existsUnique_twRel
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_6b.hex_f4.Thm_GlobalTheory_T_abelianPartValues_of_expansionLaws
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_T_abelianPartValues_torsion_pairing_separation_integral
import Theorems.hex_8f.hex_dc.Thm_GlobalTheory_T_abelianPartsIsoLabels_of_thetaPoint_and_values
import Theorems.hex_8f.hex_0a.Thm_GlobalTheory_T_arcTorsionValues_norms_integral_positive
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_T_degenerationData_torsion_structure_algClosed
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_T_degenerationIso_comm_induced_label_maps
import Theorems.hex_25.hex_11.Thm_GlobalTheory_T_degenerationRecognition_of_abelianPartsIsoLabels
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_T_degenerationValues_int_of_admissibleBase
import Theorems.hex_22.hex_eb.Thm_GlobalTheory_T_exists_torsion_isometry_uniformised_model
import Theorems.hex_49.hex_6c.Thm_GlobalTheory_T_families_values_correspond
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_T_modelSeries_eq_unit_mul_thetaPoint
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_T_theta_constants_eq_degeneration_series
import Theorems.hex_19.hex_94.Thm_GlobalTheory_T_torsionIsometry_values_isTorsionLabelSystem
import Theorems.hex_70.hex_2e.Thm_GlobalTheory_T_torsionLabelSystem_twist_by_compatible_roots
import Theorems.hex_a9.hex_6b.Thm_GlobalTheory_T_torsionLabelSystems_proportional_series_match_torsion
import Theorems.hex_64.hex_1e.Thm_GlobalTheory_T_torsionLabelSystems_series_scalar_independent_of_level
import Theorems.hex_19.hex_38.Thm_GlobalTheory_T_torsionPairing_values_of_familiesValues
import Theorems.hex_cc.hex_34.Thm_GlobalTheory_T_torus_torsion_points_correspond_values
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_17.hex_cb.Thm_GlobalTheory_ValuesExist_exists_integral_values
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ModelData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
namespace GlobalTheory.ModelData
theorem _root_.solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra (FractionRing O') C] (A : Lift a C) (u : Cˣ) (r : ℕ → Cˣ) (o : Full D C) (M : Mdl o) (f : O' →+* M.W) (u₀ : M.W), A.ν.IntN → Roots u r → ‖(u : C)‖ < 1 → (u : C) = algebraMap (FractionRing M.W) C (algebraMap _ _ u₀) → (∀ x, algebraMap (FractionRing M.W) C (algebraMap _ _ (f x)) = algebraMap (FractionRing O') C (algebraMap _ _ x)) → ∀ n : ℕ, n.Prime → Odd n → ‖(n : C)‖ = 1 → (∀ j, o.I.ζ (n ^ j) = A.I.ζ (n ^ j) ∧ ∀ p : D.La → (A.N.twist A.be u).QT ((n ^ j) ^ 2), (∀ x, TwRel A.be u (r ((n ^ j) ^ 2)) (A.q _ x) (p x)) → o.Theta (n ^ j) fun x => (A.N.twist A.be u).tx (n ^ j) (p x)) → ∃ (N' : NumD C) (ν' : NumOf M.P.D.toPre C N') (J : NumD.Iso (A.N.twist A.be u) N'), (∀ (x : 𝓞 E) y, ν'.eX (J.e (A.arc.act x y)) = x • ν'.eX (J.e y)) ∧ (∀ j x (p : (A.N.twist A.be u).QT (n ^ j)) (q' : N'.QT (n ^ j)) p' z, TwRel A.be u (r (n ^ j)) (A.q _ x) p → q'.1.1.toAdd = J.e p.1.1.toAdd → J.Rel p.1.2 q'.1.2 → ν'.QPt p' q' → z.left = (o.I.ev (n ^ j) x).left ≫ M.φ → M.P.ToA C (n ^ j) p' z) ∧ ∃ (DW : DegPre M.W) (_ : Module (𝓞 E) DW.X) (oW : letI := H.starRing; DW.OAct (𝓞 E)) (φ : _) (he : _) (w : _) (e : _) (νW : NumOf DW C (A.N.twist A.be u)), GlobalTheory.LN.Match a f u₀ DW oW φ he w e ∧ (∀ y, νW.eX y = e (A.ν.eX y)) ∧ (∀ x, (νW.eA x).left ≫ φ = (A.ν.eA x).left) ∧ GeoIso νW ν' J.toIso := by
  intro hV _ _ _ hT _ _ E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hO C _ _ _ _ _ _ A u r o M f u₀ hI hr hu1 hu hf n hn ho hn1 hθ
  letI := H.starRing
  have hL : Laws := hV.1.1
  have hL2 : Laws2 := hV.1.2.1
  obtain ⟨_, _⟩ := local_of_arcBase hO
  have hGt := GlobalTheory.T.torus_torsion_points_correspond_values
  have hFam := GlobalTheory.T.families_values_correspond hL hL2
  have hWp := GlobalTheory.T.torsionPairing_values_of_familiesValues hGt hFam
  have hUth := GlobalTheory.T.abelianPartValues_of_expansionLaws hL
  have hUrec := GlobalTheory.T.degenerationRecognition_of_abelianPartsIsoLabels (GlobalTheory.T.abelianPartsIsoLabels_of_thetaPoint_and_values hL hT hUth)
  have hDvr := M.cdv.1
  have hAdm : AdmBase M.W (IsLocalRing.maximalIdeal M.W) := ⟨inferInstance, inferInstance, inferInstance, M.cdv.2.1⟩
  have hn0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 hn.ne_zero
  have hp : ∀ j, 0 < n ^ j := fun j => pow_pos hn.pos j
  have xO : CExt O' ⊥ C := ⟨fun x => hf x ▸ M.ext.1 _, fun x hx => by
    rw [Ideal.mem_bot.1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
  have xW : CExt M.W ⊥ C := ⟨M.ext.1, fun x hx => by
    rw [Ideal.mem_bot.1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
  obtain ⟨DW, mW, oW, φ, he, w, e, νW, hM, hX, hA, hE, hB, hg⟩ := exists_twisted_pull hL a A u f u₀ hu hf
  obtain ⟨S, hS⟩ := exists_unitBall C
  obtain ⟨N', ν', hI'⟩ := ValuesExist.exists_integral_values hL M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C S
    fun x => (hS _).2 (M.ext.1 x)
  have hI'' : ν'.IntN := ⟨S, hS, hI'⟩
  obtain ⟨Q', hQ'⟩ := GlobalTheory.T.degenerationValues_int_of_admissibleBase M.W _ hAdm M.P.D C M.ext N' ν' hI''
  obtain ⟨Q, hQ, -⟩ := (GlobalTheory.T.arcTorsionValues_norms_integral_positive E H D l Xo c W₀ Y O' b ϖ a hO C xO A hI).2.2 u hu1
  have tN : A.N.toNumB.Tors n a.D₀.P.g := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 hUth O' a.D₀ a.even a.bimult C xO A.N A.ν hI n hn ho hn1
  have tW : (A.N.twist A.be u).toNumB.Tors n DW.P.g := hg ▸ tN
  have tN' := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 hUth M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C xW N' ν' hI'' n hn ho hn1

  obtain ⟨lA, linA⟩ := GlobalTheory.T.torsionIsometry_values_isTorsionLabelSystem hGt hWp E H D O' a.D₀ a.oa a.even a.bimult C A.I A.N A.ν A.q A.hq
  have ex : ∀ (k : ℕ) (x : D.La), ∃ p : (A.N.twist A.be u).QT k, 0 < k → TwRel A.be u (r k) (A.q k x) p := fun k x => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨p, h, -⟩ := existsUnique_twRel A.be u (r k) (hr.pow hk) (A.q k x)
      exact ⟨p, fun _ => h⟩
  choose lab hlab using ex
  have lT := GlobalTheory.T.torsionLabelSystem_twist_by_compatible_roots C A.N D.La D.EF A.I.ζ A.q _ A.be u r hr lA lab fun k hk x => hlab k x hk

  obtain ⟨I', hζ, hTo⟩ := GlobalTheory.T.exists_torsion_isometry_uniformised_model hV.1 hGt E H D C o M N' ν'
  have G' := hGt M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C N' ν'
  choose lab' hlab' using fun (k : ℕ) (x : D.La) => ((G'.2.2.2.2 k).1 (I'.ev k x)).exists
  obtain ⟨lM, linM⟩ := GlobalTheory.T.torsionIsometry_values_isTorsionLabelSystem hGt hWp E H D M.W M.P.D.toPre M.P.oD M.P.D.psi_even M.P.D.tau_bimult C I' N' ν' lab' hlab'
  have refl' : ∀ k x, QkPt.Equiv _ C (I'.ev k x) (I'.ev k x) := fun k x =>
    ((G'.2.2.2.2 k).2.2 _ _ _ _ (hlab' k x) (hlab' k x)).2 ((N'.qEq_equivalence k).refl _)
  have th := fun j => GlobalTheory.T.modelSeries_eq_unit_mul_thetaPoint hL (GlobalTheory.T.theta_constants_eq_degeneration_series hV hGt hFam) E H D C o M N' ν' (n ^ j) ho.pow (I'.ev _) (lab' _) _
    (fun x z hz => hTo _ (pow_pos (hp j) 2) x _ z (refl' _ x) hz) (hlab' _)
    ((hθ j).2 (lab _) fun x => hlab _ x (pow_pos (hp j) 2))
  have h3 : 3 ≤ n ^ 1 := by
    have := hn.two_le
    obtain ⟨t, rfl⟩ := ho
    rw [pow_one]; omega
  obtain ⟨c₀, hc₀, hc⟩ := GlobalTheory.T.torsionLabelSystems_series_scalar_independent_of_level C _ N' D.La D.EF A.I.ζ I'.ζ lab lab' n ho lT lM (fun j => (th j).1)
    (Function.ne_iff.1 ((th 1).2 h3))
  obtain ⟨mt, hmt⟩ := GlobalTheory.T.torsionLabelSystems_proportional_series_match_torsion C _ N' D.La D.EF A.I.ζ I'.ζ lab lab' n hn ho (eq_zero_of_nsmul D) lT lM A.I.ζ_pow I'.ζ_pow
    (fun j => by rw [hζ]; exact (hθ j).1) c₀ hc₀ hc
  obtain ⟨J, hJ, hGeo⟩ := hUrec M.W DW M.P.D.toPre hE hB M.P.D.psi_even M.P.D.tau_bimult C _ N' νW ν' Q Q' n hn ho hn1
    hQ hQ' tW tN' mt
  have hJ' := fun j p p' h₁ h₂ => (hmt j p p').1 (hJ j p p' h₁ h₂)
  refine ⟨N', ν', J, fun x y => ?_, fun j x p q' p' z h₁ h₂ h₃ h₄ h₅ => ?_,
    DW, mW, oW, φ, he, w, e, νW, hM, hX, hA, hGeo⟩
  · have key := GlobalTheory.T.degenerationIso_comm_induced_label_maps C _ N' D.La D.EF A.I.ζ I'.ζ lab lab' n hn.one_lt lT lM J hJ'
      (fun j => (GlobalTheory.T.degenerationData_torsion_structure_algClosed C _ n _ hn0 tW j).2.2.1)
      (A.ν.eX.symm.toAddMonoidHom.comp ((DistribMulAction.toAddMonoidHom _ x).comp A.ν.eX.toAddMonoidHom))
      (ν'.eX.symm.toAddMonoidHom.comp ((DistribMulAction.toAddMonoidHom _ x).comp ν'.eX.toAddMonoidHom)) (x • ·)
      (fun j v => by
        obtain ⟨z, hz⟩ := linA _ (hp j) x v
        refine ⟨A.ν.eX.symm z, ?_⟩
        rw [(hlab _ _ (hp j)).1, (hlab _ _ (hp j)).1]
        exact (A.ν.eX.symm_apply_apply _).symm.trans ((congrArg A.ν.eX.symm hz).trans
          ((map_add _ _ _).trans (congrArg _ (map_nsmul _ _ _)))))
      (fun j v => by
        obtain ⟨z, hz⟩ := linM _ (hp j) x v
        exact ⟨ν'.eX.symm z, (ν'.eX.symm_apply_apply _).symm.trans ((congrArg ν'.eX.symm hz).trans
          ((map_add _ _ _).trans (congrArg _ (map_nsmul _ _ _))))⟩) y
    exact (congrArg ν'.eX key).trans (ν'.eX.apply_symm_apply _)
  · obtain rfl : p = lab _ x :=
      (existsUnique_twRel A.be u (r (n ^ j)) (hr.pow (hp j)) (A.q _ x)).unique h₁ (hlab _ x (hp j))
    obtain ⟨x₁, a₁, a₂⟩ := hJ' j _ q' h₂ h₃
    have a₃ := (lM.2.1 _ (hp j) x₁ x).2 ((lT.2.1 _ (hp j) x₁ x).1 a₁)
    have E' := N'.qEq_equivalence (n ^ j)
    exact hTo _ (hp j) x p' z (((G'.2.2.2.2 _).2.2 _ _ _ _ (hlab' _ x) h₄).2 (E'.trans (E'.symm a₃) a₂)) h₅
end GlobalTheory.ModelData
