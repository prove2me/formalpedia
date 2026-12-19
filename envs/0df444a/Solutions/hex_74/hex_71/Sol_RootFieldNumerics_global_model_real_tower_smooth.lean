-- Prove2me | solution 1 for RootFieldNumerics.global_model_real_tower_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T04:14:20.669156+00:00
-- url     : https://prove2.me/submissions/64413b16-0718-470b-9d61-46e2ef36a133

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_71.hex_94.Def_Development_WeilBound_CoreStatements_FlagImmersions_GeoNumOneLinear
import Definitions.hex_15.hex_d0.Def_Development_WeilBound_CoreStatements_FlagImmersions_InvNatCastMem
import Definitions.hex_15.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsResDegree
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
import Definitions.hex_b2.hex_87.Def_Development_WeilBound_CoreStatements_FlagImmersions_VertCloseStep
import Definitions.hex_fa.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimes
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_4a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerM1NefStatement
import Definitions.hex_b1.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPullbackCompatibleStatement
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_72.hex_c8.Def_Development_WeilBound_CoreStatements_FlagImmersions_GlobalModelRealTowerSmooth
import Theorems.hex_17.hex_97.Thm_RootFieldNumerics_Ref_level
import Theorems.hex_6f.hex_4e.Thm_CoverDenseAlt_mul_left
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_bc.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_exists_comparison
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_sum_bound
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_KeyFam_PerLev_level
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8a.hex_6f.Thm_GlobalTheory_LevelComparison_exists_comparison
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a1.hex_ce.Thm_GlobalTheory_T_exists_sandwich_of_hodge_tate_free
import Theorems.hex_29.hex_ec.Thm_GlobalTheory_T_good_tower_M1_nef
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e6.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
import Theorems.hex_6b.hex_7f.Thm_PositivityTheory_HtPt_Twhopf_level
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_87.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_sum_bound
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0a.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_ab.hex_6d.Thm_RootFieldNumerics_Ref_sum_padicValNat_log
import Theorems.hex_b7.hex_90.Thm_RootFieldNumerics_Ref_val_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
open RootFieldNumerics.Ref
namespace RootFieldNumerics
theorem _root_.solution : Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : RootTower (CMType H) (D.p + D.q)) (o : GoodOrigin Y T) (II : IntersectionSystem), IsGlobal Xo l c Y → o.Extra → IsFullIntersectionSystem II → 1 ≤ D.p → 1 ≤ D.q → (realOf o.toTowerOrigin).RefLinked II := by
  intro hG E _ _ _ _ H D Xo l c Y _ T o II hY hX hII hp hq
  have hFar : HT.FarguesHodgeTate := hG.2.2.2.2.2.2.1
  have hRes : ResExistsStatement := hG.2.2.2.2.2.2.2.2.2.1.resExists
  have hM1 := GlobalTheory.T.good_tower_M1_nef hG E H D Xo l c Y T o II hY hII hp hq
  choose C₀ hC₀ using fun a => val_bound E H D l (Xo l) c Y (o.Sys a) (o.Fx a) (o.R a) (o.refOr a)
  choose e L s hs hs' using o.ample
  have hn : ∀ a, ∃ n : ℕ, ∀ b k, -((o.refOr a).Re.ref b).a k ≤ n := fun a => by
    obtain ⟨x, hx⟩ := (Set.finite_range fun p : Option (RootIx D) × (o.R a).K =>
      (-((o.refOr a).Re.ref p.1).a p.2).toNat).bddAbove
    exact ⟨x, fun b k => (Int.self_le_toNat _).trans (by exact_mod_cast hx ⟨(b, k), rfl⟩)⟩
  choose n hn using hn
  obtain ⟨C₃, hC₃⟩ := OrRef.sum_bound o.toTowerOrigin
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₁ : ℝ := ∑ a, |C₀ a| with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC₁a : ∀ a, C₀ a ≤ C₁ := fun a => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |C₀ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  refine ⟨(D.p + D.q : ℕ) * (C₁ / Real.log 2 + C₃), fun a => ((o.Sys a).th none).rsmul ((n a : ℝ) * e a),
    fun a => (o.refOr a).Re.PBs II, fun a => ReciprocityTheory.AnForm.M.isPotentialRsmul _ _ _ ((o.Sys a).sing none).1,
    fun B hB a => ?_⟩
  obtain ⟨i, hi⟩ := OrRef.exists_comparison (o.refOr a) (o.ref_deg a) (o.Or B a)
  have hSp : ∀ p ∈ o.S B, p.Prime := (o.Or B a).𝔐.S_prime
  have hdisc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ o.S B := by
    intro p hp hd
    refine (o.S_iff B p).mpr ⟨hp, Or.inr ((o.bad_iff p).mpr ⟨hp, ?_⟩)⟩
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd 2) _
  have hsand : ∀ p ∈ o.S B, ∃ κ, HT.IsCp p κ ∧ HT.Sandwich (o.Or B a).𝔐 p κ := fun p hpS => by
    haveI : Fact p.Prime := ⟨hSp p hpS⟩
    exact GlobalTheory.T.exists_sandwich_of_hodge_tate_free hFar E H D l (Xo l) c _ _ Y _ _ _ _ _ (o.Or B a).𝔐 p hpS (by omega) (o.omVB B a p hpS)
  obtain ⟨q, m, hq0, hm0, hmS, hlog, hval⟩ := hC₀ a (o.S B) (T.M B a) (o.Or B a) i hi hdisc hsand
  obtain ⟨K, _, ι, _, P, Re, Re', Hl, h1, h2, h3, h4, h5, h6, h7⟩ := level hRes II hII (o.Or B a) (o.refOr a) hi
    (o.smooth B a).1 (o.ref_top a) (o.ref_deg a)
    (fun x => by
      obtain ⟨U, lam, a1, a2, a3, a4, -⟩ := hX.1 a x
      exact ⟨U, lam, a1, a2, a3, a4⟩)
    (s a) (hs a) (hs' a ℂ) (n a) (hn a) (fun p hpS => hM1 B a p ((o.S_iff B p).1 hpS)) hq0 hm0 hmS hval
  refine ⟨K, inferInstance, ι, inferInstance, P, Re, Re', o.S B, _, Hl, congrArg PB.toWtS h1, congrArg PB.toWtS h2, h3,
    fun p hpS => ⟨hSp p hpS, by positivity⟩, h4, h5, h6, h7, ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have e1 : ∑ p ∈ o.S B, (padicValNat p (m ^ (D.p + D.q)) : ℝ) / q * Real.log p =
      (∑ p ∈ o.S B, (padicValNat p (m ^ (D.p + D.q)) : ℝ) * Real.log p) / q := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 := sum_padicValNat_log hSp (pow_pos hm0 (D.p + D.q))
  rw [Nat.cast_pow, Real.log_pow] at e2
  have hlB : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have h₄ : C₁ ≤ C₁ / Real.log 2 * Real.log B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlB hC₁0
  have h₅ : ∑ p ∈ o.S B, (if p = 2 then 2 else 1 / ((p : ℝ) - 1)) * Real.log p ≤ C₃ * Real.log B := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hC₃ B hB)
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hv : (0 : ℝ) ≤ 2 * padicValInt p (discr E) := by positivity
    nlinarith [mul_nonneg hv hl]
  have h₆ : Real.log m ≤ q * ((C₁ / Real.log 2 + C₃) * Real.log B) := by
    refine hlog.trans (mul_le_mul_of_nonneg_left ?_ hq'.le)
    have := hC₁a a
    nlinarith
  rw [e1, div_le_iff₀ hq']
  refine e2.trans ?_
  have := mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg (D.p + D.q) : (0 : ℝ) ≤ _)
  refine this.trans (le_of_eq ?_)
  ring
end RootFieldNumerics
