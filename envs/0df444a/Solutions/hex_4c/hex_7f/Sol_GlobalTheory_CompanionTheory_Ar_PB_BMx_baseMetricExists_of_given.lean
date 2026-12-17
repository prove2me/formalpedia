-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BMx.baseMetricExists_of_given
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:17.150498+00:00
-- url     : https://prove2.me/submissions/3b5d9715-0ee1-4887-ac08-7062d59a2b57

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_34.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedAtlasSncSectionStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_eb.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsClosedStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
import Definitions.hex_b4.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsArithVarOfSncModelStatement
import Definitions.hex_e9.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerBoundHeightOnBoundaryStatement
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFiniteFrameCoverStatement
import Definitions.hex_49.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelFrameHeightComparisonStatement
import Definitions.hex_cc.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelGlobalHeightIdentityStatement
import Definitions.hex_9e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CutoffFunctionOnCompatibleAtlasStatement
import Definitions.hex_57.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockGBlockDiagPosDefStatement
import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalHoloIsPeriodGramBlockGBaseGramStatement
import Definitions.hex_8f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelHeightLowerEstimateStatement
import Definitions.hex_71.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelResolutionIntegrabilityStatement
import Definitions.hex_55.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricExistsOfGiven
import Theorems.hex_e9.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_card_cmType_pos
import Theorems.hex_10.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_exists_coordsAt_lift
import Theorems.hex_10.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_mem_bdry_conj_iff
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_gramAt_wFrame
import Theorems.hex_14.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_dualGramAt_omFrame
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_65.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsHolMarkingOn_mono
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_be.hex_a9.Thm_GlobalTheory_CompanionTheory_Relay_exists_local_holo_isPeriodGram_blockG_baseGram
import Theorems.hex_8e.hex_29.Thm_GlobalTheory_CompanionTheory_Relay_flagModel_frame_height_comparison
import Theorems.hex_0b.hex_e9.Thm_GlobalTheory_CompanionTheory_Relay_flagModel_height_lower_estimate
import Theorems.hex_52.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_flagModel_resolution_integrability
import Theorems.hex_15.hex_68.Thm_GlobalTheory_CompanionTheory_Relay_isArithVar_of_snc_model
import Theorems.hex_bb.hex_ca.Thm_GlobalTheory_CompanionTheory_Relay_lowerBound_height_on_boundary
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_53.hex_1b.Thm_GlobalTheory_MatchParts_norm_le
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_3f.hex_5c.Thm_GlobalTheory_T_adapted_atlas_snc_section
import Theorems.hex_1f.hex_c1.Thm_GlobalTheory_T_blockG_blockDiag_posDef
import Theorems.hex_f3.hex_14.Thm_GlobalTheory_T_boundary_points_closed
import Theorems.hex_2a.hex_30.Thm_GlobalTheory_T_cutoff_function_on_compatible_atlas
import Theorems.hex_fd.hex_f7.Thm_GlobalTheory_T_exists_finite_frame_cover
import Theorems.hex_6f.hex_11.Thm_GlobalTheory_T_exists_local_holo_isPeriodGram_blockG_baseGram
import Theorems.hex_f0.hex_7a.Thm_GlobalTheory_T_flagModel_frame_height_comparison
import Theorems.hex_2a.hex_69.Thm_GlobalTheory_T_flagModel_global_height_identity
import Theorems.hex_c0.hex_dc.Thm_GlobalTheory_T_flagModel_height_lower_estimate
import Theorems.hex_78.hex_c6.Thm_GlobalTheory_T_flagModel_resolution_integrability
import Theorems.hex_c5.hex_11.Thm_GlobalTheory_T_isArithVar_of_snc_model
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_T_isClosed_section_boundary
import Theorems.hex_7a.hex_47.Thm_GlobalTheory_T_lowerBound_height_on_boundary
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_61.hex_45.Thm_GlobalTheory_UnitTheta_norm_le
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_51.hex_09.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_Btw_mono
import Theorems.hex_63.hex_a5.Thm_PositivityTheory_Xgp_c_bm_exists_local_HoldsOff_mono
import Theorems.hex_23.hex_03.Thm_PositivityTheory_Xgp_c_bm_exists_period_HolM_mono
import Theorems.hex_5a.hex_4c.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_good
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_a1.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Semi_nb
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x}
namespace GlobalTheory.CompanionTheory.Ar.PB.BMx
theorem _root_.solution : Given → PB.BaseMetricExists := by
  intro hG E _ _ _ H D l Xo₀ c Y S K _ ι _ Φ _ y M 𝔐 tie d hp hq hcov hsnc
  classical
  obtain ⟨Xo, rfl⟩ : ∃ Xo : ∀ l' : Level H, Moduli D l', Xo l = Xo₀ :=
    ⟨Function.update (fun l' => (hG.1.2.1 E H D l' (by omega)).some) l Xo₀, Function.update_self ..⟩
  classical
  set n := Fintype.card (CMType H) * D.p * D.q with hn
  have hn1 : 1 ≤ n := by
    have : 0 < Fintype.card (CMType H) := card_cmType_pos E H
    exact Nat.mul_pos (Nat.mul_pos this hp) hq
  obtain ⟨bd, hbd, hint⟩ := hsnc
  have harith := GlobalTheory.T.isArithVar_of_snc_model 𝔐.X M.Ω 𝔐.ξ (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.x n bd hn1 𝔐.tie hbd
  obtain ⟨hcl, htor, hconj⟩ := GlobalTheory.T.boundary_points_closed 𝔐.X M.Ω 𝔐.ξ (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.x
    (abLocus 𝔐.t.G) bd 𝔐.tie hint
  obtain ⟨Rb, L, s, nb, m, W, potL, sec, snc, norm_le, hbdry, hrconj⟩ :=
    GlobalTheory.T.lowerBound_height_on_boundary (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.Ω M.x n bd hbd harith hcl htor hconj
  obtain ⟨Bat, adapted⟩ := GlobalTheory.T.adapted_atlas_snc_section Rb.A L s m W potL sec snc norm_le
  have hInt : ∀ (x : Rb.X) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X), CoordsAt 𝔐.ξ M.x z (Rb.lift x x) →
      (x ∉ bdry s ↔ 𝔐.Interior z) := fun x z hz => by
    rw [hbdry x, hint z _ hz, not_not]
  have hZ : IsClosed (bdry s) := GlobalTheory.T.isClosed_section_boundary n Rb.X Rb.A L s sec
  obtain ⟨q, O, F, hO, hOc, hF, hgood⟩ :=
    GlobalTheory.T.exists_finite_frame_cover K ι Φ y (CMType H) (D.p + D.q) D.p n M Rb
  have hgood' : ∀ l, ∀ x ∈ O l, M.GoodAt (F l) (mCoordIdeal (Rb.lift x x)) :=
    fun l x hx => hgood l x (subset_closure hx)
  have hr : ∀ x, x ∉ bdry s → Real.exp 1 ≤ rW L s x := fun x _ => by
    have := norm_le x
    unfold rW
    linarith
  have hb := fun (i : Fin q) (τ : CMType H) => GlobalTheory.T.cutoff_function_on_compatible_atlas n D.p D.q Rb.X Rb.A Bat (bdry s) (closure (O i)) (O i) (rW L s)
    (baseGram tie (F i) τ Rb) adapted.1 adapted.2.1 adapted.2.2.1 hZ isClosed_closure (hO i) subset_closure hr
    (fun k w₀ hw₀ hc => GlobalTheory.T.flagModel_global_height_identity hG E H D Xo l c Y S K ι Φ y M 𝔐 tie n Rb L s Bat potL sec norm_le adapted hInt (F i)
      (hF i) τ k w₀ hw₀ (hgood i _ hc))
  choose C₀ hC₀ using fun i τ => (hb i τ).2
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, ∀ i τ, C₀ i τ ≤ Cst := by
    refine ⟨∑ i, ∑ τ, |C₀ i τ|, fun i τ => ?_⟩
    calc C₀ i τ ≤ |C₀ i τ| := le_abs_self _
      _ ≤ ∑ τ, |C₀ i τ| := Finset.single_le_sum (f := fun τ => |C₀ i τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
      _ ≤ ∑ i, ∑ τ, |C₀ i τ| := Finset.single_le_sum (f := fun i => ∑ τ, |C₀ i τ|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hcoords : ∀ x : Rb.X, ∃ z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X, CoordsAt 𝔐.ξ M.x z (Rb.lift x x) := exists_coordsAt_lift E H D Xo l c Y S K ι Φ y M 𝔐 n Rb
  have hgr := fun (i : Fin q) (τ : CMType H) (x : Rb.X) (hx : x ∈ O i \ bdry s) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X)
      (hz : CoordsAt 𝔐.ξ M.x z (Rb.lift x x)) =>
    GlobalTheory.T.flagModel_frame_height_comparison E H D Xo l c Y S K ι Φ y M 𝔐 tie (F i) (hF i) τ (Rb.lift x x) z hz ((hInt x z hz).1 hx.2) (hgood' i x hx.1)
  obtain ⟨hom, hdeg, hind, hconjH⟩ := GlobalTheory.T.flagModel_resolution_integrability E H D Xo l c Y S K ι Φ y M 𝔐 tie n Rb s hInt q O F hOc hF hgood'
  have hper : ∀ i, ∀ x ∈ O i \ bdry s, ∃ V Pi, x ∈ V ∧
      IsPeriodOn Rb.A D.p V Pi (fun τ x' => blockG (baseGram tie (F i) τ Rb x')) := by
    intro i x hx
    have := fun τ => GlobalTheory.T.exists_local_holo_isPeriodGram_blockG_baseGram hG E H D Xo l c Y S K ι Φ y M 𝔐 tie hp hq n Rb s hInt hZ (F i) (hF i) τ x hx.2 (hgood' i x hx.1)
    choose V P hV hxV hP hPG using this
    refine ⟨⋂ τ, V τ, P, Set.mem_iInter.2 hxV, isOpen_iInter_of_finite hV, fun τ a b => ?_, fun τ x' hx' => hPG τ x' (Set.mem_iInter.1 hx' τ)⟩
    intro k
    exact (hP τ a b k).mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.iInter_subset _ τ)))
  obtain ⟨lI, xI, hxI, VI, PiI, hxV, hPer, himm⟩ := GlobalTheory.T.flagModel_height_lower_estimate hG E H D Xo l c Y S K ι Φ y M 𝔐 tie hp hq d hcov Rb s hInt hZ q O F hO hOc hF hgood'
  refine ⟨{ Rb := Rb, L := L, s := s, nb := nb, m := m, W := W, potL := potL, sec := sec, snc := snc, norm_le := norm_le,
            Bat := Bat, adapted := adapted, q := q, O := O, O_open := hO, O_cover := hOc, F := F, isFrame := hF, good := hgood'
            G := fun i τ x => blockG (baseGram tie (F i) τ Rb x)
            G_pos := ?_, G_smooth := fun i τ a b => (hb i τ).1 a b
            Cst := Cst
            size := fun i τ x hx => ((hC₀ i τ Cst (hCst i τ)).1 x ⟨subset_closure hx.1, hx.2⟩)
            grad := fun i τ a b k w hw hx => (hC₀ i τ Cst (hCst i τ)).2 a b k w hw ⟨subset_closure hx.1, hx.2⟩
            period := hper
            immersion := ⟨lI, xI, hxI, VI, PiI, hxV, hPer, himm⟩
            hom := hom, hom_deg := hdeg, induced := hind }, ?_, ?_⟩
  · intro i τ x hx
    obtain ⟨z, hz⟩ := hcoords x
    exact GlobalTheory.T.blockG_blockDiag_posDef D.p D.q _ (hgr i τ x hx z hz).2.1
  · refine ⟨hInt, fun i τ x hx z hz => ?_, fun i τ x hx z hz => ?_⟩
    · exact gramAt_wFrame tie (F i) τ (hgr i τ x hx z hz).1
    · exact dualGramAt_omFrame tie (F i) τ (hgr i τ x hx z hz).1 (hgr i τ x hx z hz).2.1 (hgr i τ x hx z hz).2.2
  · refine ⟨fun x x' ho => ?_, fun p z hz x hx ho => hconjH p z hz x hx ho⟩
    exact ⟨mem_bdry_conj_iff (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.Ω M.x n bd Rb s hbdry htor hconj x x' ho, hrconj x x' ho⟩
end GlobalTheory.CompanionTheory.Ar.PB.BMx
