-- Prove2me | solution 1 for GlobalTheory.Mum.Recog.scalar_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:48:55.618432+00:00
-- url     : https://prove2.me/submissions/dbe4bfe3-b85b-4396-abc9-4176bb5e3336

import Mathlib
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIsIffPull
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerRecognition
import Theorems.hex_68.hex_32.Thm_GlobalTheory_Mum_Recog_tx_nest
import Theorems.hex_3b.hex_e7.Thm_GlobalTheory_Mum_Recog_io_pow
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_Mum_Recog_addCommGroup_nsmul_identity
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_Ex_NumD_qEq_iff
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_2e.hex_23.Thm_GlobalTheory_Ex_OneLevel_tx_congr
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_4b.hex_ff.Thm_GlobalTheory_ModelData_LabelMatch_tx_congr
import Theorems.hex_f6.hex_8b.Thm_GlobalTheory_ModelData_Scalar_tx_congr
import Theorems.hex_d0.hex_3b.Thm_GlobalTheory_ModelData_Scalar_tx_nest
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_4a.Thm_GlobalTheory_TwistLabels_qEq_iff
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Recog
open GlobalTheory.Ex GlobalTheory.TorusExt GlobalTheory.SeriesCompare GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}
namespace GlobalTheory.Mum.Recog
theorem _root_.solution (hn : Odd n) (w : TowerIso N N' n) (hX : ∀ (z z' : N'.X), n • z = n • z' → z = z')
    (hd : ∀ g : N.Gt, ∃ g', g' ^ n = g)
    (hc : ∀ j, ∃ c : Cˣ, ∀ q, N'.tx (n ^ j) (w.io j q) = c * N.tx (n ^ j) q)
    (h0 : ∃ q : N.QT ((n ^ 1) ^ 2), N.tx (n ^ 1) q ≠ 0) :
    ∃ c₀ : C, c₀ ≠ 0 ∧ ∀ j q, N'.tx (n ^ j) (w.io j q) = c₀ * N.tx (n ^ j) q := by
  have down : ∀ (c : C) (j : ℕ), (∀ q, N'.tx (n ^ (j + 1)) (w.io (j + 1) q) = c * N.tx (n ^ (j + 1)) q) →
      ∀ q, N'.tx (n ^ j) (w.io j q) = c * N.tx (n ^ j) q := by
    intro c j H q
    have hK : (n ^ (j + 1)) ^ 2 = n * ((n ^ j) ^ 2 * n) := by ring
    have hK' : (n ^ (j + 1)) ^ 2 = (n ^ j) ^ 2 * n ^ 2 := by ring
    obtain ⟨g, hg⟩ := hd q.1.2
    have hq := N.mem_QT.1 q.2
    let Q : N.QT ((n ^ (j + 1)) ^ 2) := ⟨(q.1.1 ^ n, g), by
      refine N.mem_QT.2 ?_
      show g ^ (n ^ (j + 1)) ^ 2 = N.io (Multiplicative.toAdd (q.1.1 ^ n))
      rw [hK, pow_mul g n, hg, pow_mul q.1.2, hq, toAdd_pow, N.io_nsmul]⟩
    have t₁ : N.tx (n ^ (j + 1)) Q = N.tx (n ^ j) q := tx_nest N hn hn.pow (pow_succ' n j) Q q rfl hg.symm
    let upq : N.QT ((n ^ (j + 1)) ^ 2) := ⟨(q.1.1 ^ n ^ 2, q.1.2), by
      refine N.mem_QT.2 ?_
      show q.1.2 ^ (n ^ (j + 1)) ^ 2 = N.io (Multiplicative.toAdd (q.1.1 ^ n ^ 2))
      rw [hK', pow_mul q.1.2, hq, toAdd_pow, N.io_nsmul]⟩
    have eQ : Q ^ n = upq := Subtype.ext (Prod.ext (by
      show (q.1.1 ^ n) ^ n = q.1.1 ^ n ^ 2
      rw [← pow_mul, ← sq]) hg)
    have hio := N'.mem_QT.1 (w.io j q).2
    let upio : N'.QT ((n ^ (j + 1)) ^ 2) := ⟨((w.io j q).1.1 ^ n ^ 2, (w.io j q).1.2), by
      refine N'.mem_QT.2 ?_
      show (w.io j q).1.2 ^ (n ^ (j + 1)) ^ 2 = N'.io (Multiplicative.toAdd ((w.io j q).1.1 ^ n ^ 2))
      rw [hK', pow_mul (w.io j q).1.2, hio, toAdd_pow, N'.io_nsmul]⟩
    have E := N'.qEq_equivalence ((n ^ (j + 1)) ^ 2)
    have r₁ : N'.QEq (w.io (j + 1) upq) upio :=
      w.incl j q upq upio (toAdd_pow _ _) rfl (toAdd_pow _ _) rfl
    have r₂ : N'.QEq (w.io (j + 1) Q ^ n) upio := E.trans (E.symm (io_pow w (j + 1) Q n)) (eQ ▸ r₁)
    obtain ⟨z, hz⟩ := (N'.qEq_iff _ _).1 r₂
    set Q' := w.io (j + 1) Q with hQ'
    let q₁ : N'.QT ((n ^ j) ^ 2) := w.io j q * N'.qTriv _ (-z)
    have y₁ : upio.1.1.toAdd = n • Q'.1.1.toAdd + (n * (n * (n ^ j) ^ 2)) • z := by
      rw [hz]
      show n • Q'.1.1.toAdd + (n ^ (j + 1)) ^ 2 • z = _
      exact congrArg (n • Q'.1.1.toAdd + · • z) (by ring)
    have a : upio.1.1.toAdd = (n * n) • (w.io j q).1.1.toAdd := by
      show Multiplicative.toAdd ((w.io j q).1.1 ^ n ^ 2) = _
      rw [toAdd_pow, sq]
    have ey : Q'.1.1 = q₁.1.1 ^ n := by
      apply Multiplicative.toAdd.injective
      refine hX _ _ ?_
      rw [toAdd_pow]
      exact addCommGroup_nsmul_identity n ((n ^ j) ^ 2) _ _ _ z y₁ a
    have eg : q₁.1.2 = Q'.1.2 ^ n := by
      have g₁ : upio.1.2 = Q'.1.2 ^ n * N'.io z := by rw [hz]; rfl
      show (w.io j q).1.2 * N'.io (-z) = _
      rw [N'.io_neg]
      exact (eq_mul_inv_of_mul_eq g₁.symm).symm
    have t₂ : N'.tx (n ^ (j + 1)) Q' = N'.tx (n ^ j) q₁ := tx_nest N' hn hn.pow (pow_succ' n j) Q' q₁ ey eg
    have t₃ : N'.tx (n ^ j) q₁ = N'.tx (n ^ j) (w.io j q) :=
      (GlobalTheory.ModelData.Scalar.tx_congr N' hn.pow ((N'.qEq_iff _ _).2 ⟨-z, rfl⟩)).symm
    rw [← t₃, ← t₂, H Q, t₁]
  have exists_smul_pow_eq_sum_of_inFNc : ∀ (c : C) (j : ℕ), (∀ q, N'.tx (n ^ (j + 1)) (w.io (j + 1) q) = c * N.tx (n ^ (j + 1)) q) →
      ∀ q, N'.tx (n ^ 1) (w.io 1 q) = c * N.tx (n ^ 1) q := fun c j => by
    induction j with
    | zero => exact id
    | succ j ih => exact fun H => ih (down c _ H)
  obtain ⟨q₀, hq₀⟩ := h0
  obtain ⟨c₁, h₁⟩ := hc 1
  refine ⟨c₁, c₁.ne_zero, fun j => ?_⟩
  obtain ⟨c, hj⟩ := hc (j + 1)
  have e : (c : C) = c₁ := mul_right_cancel₀ hq₀ ((exists_smul_pow_eq_sum_of_inFNc c j hj q₀).symm.trans (h₁ q₀))
  rw [← e]
  exact down c j hj
end GlobalTheory.Mum.Recog
