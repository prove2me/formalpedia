-- Prove2me | solution 1 for GlobalTheory.CoverNorm.induces_twist_of_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:18:29.681563+00:00
-- url     : https://prove2.me/submissions/2b4a79c2-8548-4240-be8d-18602fd0d728

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_ab.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsPullbackPower
import Theorems.hex_4e.hex_44.Thm_GlobalTheory_CoverNorm_generatesAt_genAt_pow
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_16.hex_37.Thm_GlobalTheory_AnalyticHom_chart_le
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_c1.hex_2a.Thm_GlobalTheory_CoverNorm_appLE_apply_congr
import Theorems.hex_66.hex_1a.Thm_GlobalTheory_CoverNorm_unitAt_fnMap_of
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CubBox_chart_le
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_84.hex_43.Thm_GlobalTheory_Frames_Glue_chart_le
import Theorems.hex_c0.hex_25.Thm_GlobalTheory_Frames_Model_chart_le
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_ProjSpace_fnOf_appLE
import Theorems.hex_02.hex_d9.Thm_GlobalTheory_ProjSpace_regAt_fnMap_of
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_ProjVar_Var_pn_mPow
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_85.hex_00.Thm_GlobalTheory_PullIso_val_pull_g
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_4f.hex_0d.Thm_GlobalTheory_TrueGeo_InducedPull_chart_le
import Theorems.hex_85.hex_8e.Thm_GlobalTheory_TrueGeo_InducedPull_inf_le
import Theorems.hex_35.hex_65.Thm_GlobalTheory_TrueGeo_InducedPull_val_pull_g
import Theorems.hex_fd.hex_dc.Thm_GlobalTheory_TrueGeo_ProjTest_ratVal_eq_valAt
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_TrueGeo_Res_ratVal_eq_valAt
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_TrueGeo_SmallSec_ratVal_eq_valAt
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_bc.Thm_P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverNorm
open GlobalTheory.Cartier GlobalTheory.CxPts ReciprocityTheory.ChartRestriction.G
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
namespace GlobalTheory.CoverNorm
theorem _root_.solution {A : Adl C Y} {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+}
    {cf : HeightOneSpectrum (𝓞 F) → ℝ} (hA : A.Induced M L k cf) (V : Cover Y) (b : V.X ⟶ M.X) (hb : b ≫ M.p = V.p)
    (hj : V.j ≫ b = V.π ≫ M.j) : V.Induces (A.twist 0 (-cf)) (L.pull b hb) k := by
  haveI := M.ar.isIntegral
  obtain ⟨-, r, hr, h₁, h₂⟩ := hA
  obtain ⟨hη, e⟩ := V.φ_eq_fnMap
  set ψ := SmallSec.fnMap V.π hη with hψ
  have hφ : ∀ t, V.φ t = ψ t := fun t => by rw [e]
  have hg (x : Y.X) := generatesAt_genAt_pow A.D k x
  have hch : ∀ (i : ((L.pull b hb).B.pull V.j).ι), ∀ x ∈ ((L.pull b hb).B.pull V.j).U i,
      V.π x ∈ (L.B.pull M.j).U (fun _ => i PUnit.unit PUnit.unit) := by
    intro i x hx
    have h1 := Set.mem_iInter.1 (InducedPull.chart_le L.B b V.j i hx) PUnit.unit
    have h2 : (V.j ≫ b) x = M.j (V.π x) := by rw [hj]; rfl
    refine Set.mem_iInter.2 fun _ => ?_
    show M.j (V.π x) ∈ L.B.U _
    rw [← h2]
    exact h1
  let r' : ((L.pull b hb).B.pull V.j).ι → V.G.functionFieldˣ :=
    fun i => Units.map ψ.toMonoidHom (r fun _ => i PUnit.unit PUnit.unit)
  have hr' : ∀ i, (r' i : V.G.functionField) = ψ (r fun _ => i PUnit.unit PUnit.unit) := fun _ => rfl
  refine ⟨r', ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hmem : V.π (genericPoint V.G) ∈ (L.B.pull M.j).U (fun _ => i PUnit.unit PUnit.unit) ⊓
        (L.B.pull M.j).U (fun _ => j PUnit.unit PUnit.unit) := ⟨hch i _ hij.1, hch j _ hij.2⟩
    have h0 : genericPoint Y.X ∈ (L.B.pull M.j).U (fun _ => i PUnit.unit PUnit.unit) ⊓
        (L.B.pull M.j).U (fun _ => j PUnit.unit PUnit.unit) :=
      (genericPoint_specializes _).mem_open (TopologicalSpace.Opens.isOpen _) hmem
    have le : ((L.pull b hb).B.pull V.j).U i ⊓ ((L.pull b hb).B.pull V.j).U j ≤
        V.π ⁻¹ᵁ ((L.B.pull M.j).U (fun _ => i PUnit.unit PUnit.unit) ⊓ (L.B.pull M.j).U (fun _ => j PUnit.unit PUnit.unit)) :=
      fun x hx => ⟨hch i x hx.1, hch j x hx.2⟩
    rw [hr', hr', hr.isRatSec _ _ h0, map_mul, ← ProjSpace.fnOf_appLE V.π hη le h0 hij]
    congr 2
    have k1 := InducedPull.val_pull_g L.B M.j (fun _ => i PUnit.unit PUnit.unit) (fun _ => j PUnit.unit PUnit.unit)
      (InducedPull.inf_le _ _ _ _)
    have k2 := InducedPull.val_pull_g (L.B.pull b) V.j i j (InducedPull.inf_le _ _ _ _)
    have k3 := InducedPull.val_pull_g L.B b (i PUnit.unit) (j PUnit.unit) (InducedPull.inf_le _ _ _ _)
    refine (congrArg _ k1).trans (k2.trans ?_).symm
    refine (congrArg _ k3).trans ?_
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_apply_congr hj _ _ _ _ _
  · intro i x hx
    have hU := (hr.isEqn _ _ (hch i x hx)).generatesAt_iff.1 (hg (V.π x))
    rw [hr', hφ, ← map_pow, ← map_mul]
    exact unitAt_fnMap_of V.π hη hU
  · intro σ z y y' i e₁ e₂ hi
    change (Real.exp (-(2 * ((A.n : ℕ) : ℝ) * (A.ci (InfinitePlace.mk σ) + 0))) *
        C.pn Y σ A.D (A.m σ) (C.cx Y σ (genAt A.D (under y))) y) ^ (k : ℕ) =
      ‖ratVal (V.φ (genAt A.D (under y)) ^ (k : ℕ) * (r' i : V.G.functionField)) z‖ ^ 2 *
        Real.exp (-((L.pull b hb).φ _).φ (i PUnit.unit) y')
    let y₀ := Points.PtsOver.map b hb _ y'
    have e₂' : y₀.1 = y.1 ≫ M.j := by
      show y'.1 ≫ b = y.1 ≫ M.j
      rw [e₂, e₁, Category.assoc, hj, Category.assoc]
    have hπ₀ : V.π (under z) = under y := by
      show _ = y.1 _
      rw [e₁]
      rfl
    have hi₀ : under y ∈ (L.B.pull M.j).U (fun _ => i PUnit.unit PUnit.unit) := hπ₀ ▸ hch i _ hi
    have H := h₁ σ y y₀ (fun _ => i PUnit.unit PUnit.unit) _ e₂' hi₀ (hg _).regularAt
    rw [C.pn_mPow Y σ A.D k _ _ y (generatesAt_genAt _ _)] at H
    have hU := (hr.isEqn _ _ hi₀).generatesAt_iff.1 (hg (under y))
    have hw : ((L.pull b hb).φ _).φ (i PUnit.unit) y' = (L.φ _).φ (i PUnit.unit PUnit.unit) y₀ :=
      (L.φ _).pull_φ b hb (i PUnit.unit) y'
    have hv : ratVal (V.φ (genAt A.D (under y)) ^ (k : ℕ) * (r' i : V.G.functionField)) z =
        ratVal (genAt A.D (under y) ^ (k : ℕ) * (r fun _ => i PUnit.unit PUnit.unit : Y.Fn)) y := by
      have hU' : RegAt (V.π (under z)) (genAt A.D (under y) ^ (k : ℕ) * (r fun _ => i PUnit.unit PUnit.unit : Y.Fn)) := by
        rw [hπ₀]; exact hU.regAt
      rw [hr', hφ, ← map_pow, ← map_mul, SmallSec.ratVal_eq_valAt z (ProjSpace.regAt_fnMap_of V.π hη hU'),
        SmallSec.ratVal_eq_valAt y hU.regAt, SmallSec.valAt_fnMap V.π hη z.1 hU', ← e₁]
    rw [hw, hv, ← H, add_zero, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  · intro v e y z yt i e₁ e₂ hi
    change ((k : ℕ) : ℝ) * (A.lg v e y - ((A.n : ℕ) : ℝ) * (-cf) v) =
      Real.log (e.w (valAt z (V.φ (genAt A.D (below y.1)) ^ (k : ℕ) * (r' i : V.G.functionField))))
    have e₂' : spMap e.O.subtype ≫ (yt ≫ b) = y.1 ≫ M.j := by
      rw [← Category.assoc, e₂, Category.assoc, hj, ← Category.assoc, e₁]
    have hi' : ⊤ ≤ (yt ≫ b) ⁻¹ᵁ L.B.U (i PUnit.unit PUnit.unit) :=
      fun x hx => Set.mem_iInter.1 (hi hx) PUnit.unit
    have H := h₂ v e y (yt ≫ b) (fun _ => i PUnit.unit PUnit.unit) e₂' hi'
    have hmem : below y.1 ∈ (L.B.pull M.j).U (fun _ => i PUnit.unit PUnit.unit) := by
      have h1 : (y.1 ≫ M.j) (IsLocalRing.closedPoint _) ∈ L.B.U (i PUnit.unit PUnit.unit) := by
        rw [← e₂']
        exact hi' (Set.mem_univ _)
      exact Set.mem_iInter.2 fun _ => h1
    have hU := (hr.isEqn _ _ hmem).generatesAt_iff.1 (hg (below y.1))
    have hπ₀ : V.π (below z) = below y.1 := by
      rw [← e₁]
      rfl
    have hU' : RegAt (V.π (below z)) (genAt A.D (below y.1) ^ (k : ℕ) * (r fun _ => i PUnit.unit PUnit.unit : Y.Fn)) := by
      rw [hπ₀]; exact hU.regAt
    rw [Units.val_mul, Units.val_pow_eq_pow_val] at H
    rw [hr', hφ, ← map_pow, ← map_mul, SmallSec.valAt_fnMap V.π hη z hU', e₁, Pi.neg_apply]
    linarith [H]
end GlobalTheory.CoverNorm
