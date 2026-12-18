-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.OS.fin_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:43:55.159513+00:00
-- url     : https://prove2.me/submissions/2d5e2419-97b2-4993-8a9c-3f06a99500fb

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
import Definitions.hex_08.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SupMetricCombinationBoundStatement
import Definitions.hex_a8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentNormConstantModelsStatement
import Definitions.hex_24.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformLawsRootModelBoundStatement
import Definitions.hex_70.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFormValuationEmbeddingStatement
import Definitions.hex_f8.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormOffVarietyMulStatement
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_f7.hex_a9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_ea.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspLatticeMulComponentSectionStatement
import Definitions.hex_7b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointValuesInValueSetStatement
import Definitions.hex_ac.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelLawsSectionVolumeBoundStatement
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Theorems.hex_cd.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_hasVal_comb
import Theorems.hex_cf.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_prod_rel
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_mul_eq_mul_conj_alt
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_exists_real_of_le
import Theorems.hex_aa.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_exists_real_of_ge
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ff.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_ramOverZ_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_03.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_IsReAn_congr
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_88.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_latIn
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Rec_mem_latIn
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_mul
import Theorems.hex_71.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_mul
import Theorems.hex_a3.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_val_mul
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Small_GenFrame_rdHom_apply
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_16.hex_cd.Thm_GlobalTheory_OneBasis_ShortSum_sum_comp
import Theorems.hex_84.hex_07.Thm_GlobalTheory_OneBasis_UnifLoc_sum_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_Published_GoodChernNumbers_line
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_11.hex_0f.Thm_GlobalTheory_T_cusp_lattice_mul_component_section
import Theorems.hex_a8.hex_b6.Thm_GlobalTheory_T_point_values_in_value_set
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_T_sup_metric_combination_bound
import Theorems.hex_ca.hex_42.Thm_GlobalTheory_T_uniform_laws_root_model_bound
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8b.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_val_mul_f31c246803d4
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.GenFrame.rdHom_apply



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.OS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Rec.OS
theorem _root_.solution (hG : Top.Given) [IsGalois ℚ E] (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c)
    (e : Comp Xo c → Rul Xo c) (hL : CompLaws U h e) (hU : Ref.UnifAll Xo c)
    {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) (SS : Finset ℕ)
    (RM : Top.RootModel (CMType H) (Dw.p + Dw.q))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys)
    (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (Z : Comp Xo c) (Rd : Reading Fr h Z)
    (hOm : Or.𝔐.OmVB) (hdisc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ SS)
    (a₁ a' aτ : WZ E) (w : CMType H → ℤ) {x : ℝ} (F : FlatSec U x (e Z) (flatZ H w)) (μ m : ℕ)
    (τ : Rul Xo c) (n : ℕ) (ω : Fin n → Rul Xo c) (n₁ n' nτ nσ : Option (RootIx Dw) → ℤ)
    (Λ : ℝ) (G : Small.GenModel RM Λ) (ei : G.I ≃ Fin n) (ep bτ b : ℕ → ℝ) (c₀ ρ : ℝ)
    (hn₁ : ∀ j, (n₁ j : ℝ) = RM.coef (towerWt Dw a₁) 0 j) (hn' : ∀ j, (n' j : ℝ) = RM.coef (towerWt Dw a') 0 j)
    (hnτ : ∀ j, (nτ j : ℝ) = RM.coef (towerWt Dw aτ) 0 j)
    (hnσ : ∀ j, (nσ j : ℝ) = RM.coef (towerWt Dw (flatZ H w)) 0 j)
    (hrel : ∀ j, ((8 * μ : ℕ) : ℤ) * n₁ j = ((8 * μ : ℕ) : ℤ) * n' j + ((3 * μ : ℕ) : ℤ) * nτ j + (m : ℤ) * nσ j)
    (hτsec : τ ∈ secZ Xo c aτ)
    (hspanZ : Submodule.span ℤ (Set.range ω) = (latOn U h a₁ Z).restrictScalars ℤ)
    (hGw : ∀ j, G.w j = Fr.rd (ω (ei j)) * ∏ r', Or.e r' ^ (-n₁ (some r')))
    (hc₀ : c₀ ≤ 3 * ρ)
    (hfin : ∀ (p : ℕ), p.Prime → ∀ la : HeightOneSpectrum (𝓞 c.F), (p : 𝓞 c.F) ∈ la.asIdeal →
      (Ref.pjSys Xo c).RefBound (cuspZ Xo c U a₁) la (ramOverZ la * ep p) c₀ (Ref.phU Xo c la) ∧
      -F.cFin la ≤ ramOverZ la * b p ∧
      ∀ y : (Ref.pjSys Xo c).Pt la, 0 ≤ Ref.phU Xo c la y ∧
        ((8 * ρ * Ref.phU Xo c la y - ramOverZ la * bτ p : ℝ) : EReal) ≤ (Ref.pjSys Xo c).val y τ) :
    ∃ u : MRing RM.ι, Small.IsFormOff (mCoordIdeal RM.y) u ∧ ∀ (p : ℕ) [Fact p.Prime],
      Small.FinBounds RM.y G.w (Top.combLine (RM.line 1) n₁).a (Top.combLine (RM.line 1) n').a
        (Top.combLine (RM.line 1) nτ).a (Top.combLine (RM.line 1) nσ).a
        (Fr.rd τ * ∏ r', Or.e r' ^ (-nτ (some r'))) (Fr.rd F.s * ∏ r', Or.e r' ^ (-nσ (some r')))
        (8 * μ) (3 * μ) m u p (ep p)
        ((if p ∈ SS then 1 / ((p : ℝ) - 1) + (if p = 2 then 1 else 0) +
            (padicValInt p (discr E) : ℝ) / Module.finrank ℚ E else 0) * Top.l1 (towerWt Dw a') + 3 * bτ p / 8)
        (b p) := by
  obtain ⟨u, hoff, hu⟩ := GlobalTheory.T.uniform_laws_root_model_bound hG E H Dw l Xo c r U h e hL hU O β Y SS RM Sys Fx Or Fr Z Rd hOm hdisc
  refine ⟨u, hoff, fun p _ z hz hzu => ?_⟩
  obtain ⟨la, y, rec, hpla, hye, hrec, hrd⟩ := hu p z hz hzu
  have hpP : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨hRB, hcF, hτv⟩ := hfin p hpP la hpla
  obtain ⟨ht0, hτy⟩ := hτv y
  have hram : (0 : ℝ) < ramOverZ la := by
    exact_mod_cast Nat.pos_of_ne_zero (Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.ramOverZ_ne_zero la)
  have hNpos : ∀ nn : Option (RootIx Dw) → ℤ, 0 < ∏ r', rec r' ^ nn (some r') := fun nn =>
    Finset.prod_pos fun r' _ => zpow_pos (hrec r').1 _
  have hzp : z ∈ Small.ptsOver (PadicAlgCl p) (mCoordIdeal RM.y) := hz.1
  have hprel := prod_rel rec (fun r' => (hrec r').1) (fun r' => n₁ (some r')) (fun r' => n' (some r'))
    (fun r' => nτ (some r')) (fun r' => nσ (some r')) (8 * μ) (3 * μ) m (fun r' => hrel (some r'))
  have e1 : ((p : ℝ) ^ (-(3 * bτ p / 8))) ^ (8 * μ) * ((p : ℝ) ^ (bτ p)) ^ (3 * μ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    have : -(3 * bτ p / 8) * ((8 * μ : ℕ) : ℝ) + bτ p * ((3 * μ : ℕ) : ℝ) = 0 := by
      push_cast
      ring
    rw [this, Real.rpow_zero]
  refine ⟨∏ r', rec r' ^ n₁ (some r'), (p : ℝ) ^ (-(3 * bτ p / 8)) * ∏ r', rec r' ^ n' (some r'),
    (p : ℝ) ^ (bτ p) * ∏ r', rec r' ^ nτ (some r'), ∏ r', rec r' ^ nσ (some r'),
    ρ * Ref.phU Xo c la y / ramOverZ la, c₀ * Ref.phU Xo c la y / ramOverZ la,
    hNpos _, mul_pos (Real.rpow_pos_of_pos hp0 _) (hNpos _), mul_pos (Real.rpow_pos_of_pos hp0 _) (hNpos _), hNpos _,
    mul_eq_mul_conj_alt _ _ _ _ _ _ _ _ _ hprel e1, ?_, ?_, ?_, ?_, ?_⟩
  · have : c₀ * Ref.phU Xo c la y ≤ 3 * ρ * Ref.phU Xo c la y := mul_le_mul_of_nonneg_right hc₀ ht0
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hram]
    linarith
  · intro v hv
    obtain ⟨w₀, hw₀, hval⟩ := hRB y
    have hf : e Z * w₀ ∈ latOn U h a₁ Z := GlobalTheory.T.cusp_lattice_mul_component_section E H Dw l Xo c r U h e hL hU a₁ Z w₀ hw₀
    have hfsec : e Z * w₀ ∈ secZ Xo c a₁ := ((mem_latIn _ _ _ _).1 hf).1.1.1
    have hfmem : e Z * w₀ ∈ Submodule.span ℤ (Set.range ω) := by
      rw [hspanZ]
      exact hf
    obtain ⟨nn, hnn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hfmem
    obtain ⟨v₀, hv₀, -, hnorm⟩ := hrd a₁ n₁ hn₁ _ hfsec
    have hvalf : (Ref.pjSys Xo c).val y (e Z * w₀) = (Ref.pjSys Xo c).val y w₀ := by
      rw [(Ref.pjSys Xo c).val_mul, hye, zero_add]
    obtain ⟨X, hX, hXle⟩ := exists_real_of_le ((Ref.pjSys Xo c).val_ne_bot y w₀) hval
    have hsv : (Ref.pjSys Xo c).val y (e Z * w₀) = ((ramOverZ la * (X / ramOverZ la) : ℝ) : EReal) := by
      rw [hvalf, hX, mul_div_cancel₀ _ hram.ne']
    have hn := hnorm _ hsv
    have hsum : Fr.rd (e Z * w₀) * ∏ r', Or.e r' ^ (-n₁ (some r')) = ∑ i, nn (ei i) • G.w i := by
      rw [← hnn, Small.GenFrame.rd, ← Small.GenFrame.rd, ← Small.GenFrame.rdHom_apply, map_sum, Finset.sum_mul,
        ← Equiv.sum_comp ei]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hGw i, map_zsmul, Small.GenFrame.rdHom_apply, smul_mul_assoc]
    have hcomb := hasVal_comb hzp hv₀ G.w v (fun i => nn (ei i)) hv hsum
    have hle : ‖v₀‖ ≤ ‖v‖ := by
      rw [hcomb]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      rw [zsmul_eq_mul, norm_mul]
      calc _ ≤ 1 * ‖v i‖ := mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _)
        _ = ‖v i‖ := one_mul _
        _ ≤ ‖v‖ := norm_le_pi_norm v i
    refine le_trans ?_ hle
    rw [hn]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) (hNpos _).le
    have : X / ramOverZ la ≤ ep p + c₀ * Ref.phU Xo c la y / ramOverZ la := by
      rw [div_le_iff₀ hram, add_mul, div_mul_cancel₀ _ hram.ne']
      linarith
    linarith
  · intro wv hw
    obtain ⟨v, hv, htop, hnorm⟩ := hrd aτ nτ hnτ τ hτsec
    have hwv : wv = v := Small.ReadFinTest.hasVal_unique hzp hw hv
    rw [hwv]
    by_cases hT : (Ref.pjSys Xo c).val y τ = ⊤
    · rw [htop hT, norm_zero]
      exact mul_nonneg (Real.rpow_pos_of_pos hp0 _).le (mul_pos (Real.rpow_pos_of_pos hp0 _) (hNpos _)).le
    · obtain ⟨X, hX, hXle⟩ := exists_real_of_ge hT hτy
      have hsv : (Ref.pjSys Xo c).val y τ = ((ramOverZ la * (X / ramOverZ la) : ℝ) : EReal) := by
        rw [hX, mul_div_cancel₀ _ hram.ne']
      rw [hnorm _ hsv, ← mul_assoc, ← Real.rpow_add hp0]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) (hNpos _).le
      have : 8 * (ρ * Ref.phU Xo c la y / ramOverZ la) - bτ p ≤ X / ramOverZ la := by
        rw [le_div_iff₀ hram, sub_mul, mul_assoc, div_mul_cancel₀ _ hram.ne']
        linarith
      linarith
  · intro wv hw
    obtain ⟨v, hv, -, hnorm⟩ := hrd (flatZ H w) nσ hnσ F.s F.s_sec
    have hwv : wv = v := Small.ReadFinTest.hasVal_unique hzp hw hv
    have hmem := GlobalTheory.T.point_values_in_value_set E H Dw l Xo c la y
    have hcf : (Ref.pjSys Xo c).val y F.s = ((F.cFin la : ℝ) : EReal) := F.fin_eq la _ hmem hye
    have hsv : (Ref.pjSys Xo c).val y F.s = ((ramOverZ la * (F.cFin la / ramOverZ la) : ℝ) : EReal) := by
      rw [hcf, mul_div_cancel₀ _ hram.ne']
    rw [hwv, hnorm _ hsv]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) (hNpos _).le
    have : -b p ≤ F.cFin la / ramOverZ la := by
      rw [le_div_iff₀ hram]
      linarith
    linarith
  · have hs := GlobalTheory.T.sup_metric_combination_bound (CMType H) (Dw.p + Dw.q) RM (towerWt Dw a') n' p z rec _ hz.1.1 hn'
      (fun r' => (hrec r').1) (fun r' => (hrec r').2)
    refine le_trans hs (le_of_eq ?_)
    rw [← mul_assoc, ← Real.rpow_add hp0]
    congr 2
    ring
end GlobalTheory.CompanionTheory.Ar.Rec.OS
