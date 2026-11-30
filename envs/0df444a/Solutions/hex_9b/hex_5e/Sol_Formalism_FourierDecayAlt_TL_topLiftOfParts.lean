-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.topLiftOfParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:48.715134+00:00
-- url     : https://prove2.me/submissions/ee6957e7-832f-4e36-aa10-6280e504cb2e

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_b5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
import Theorems.hex_18.hex_8b.Thm_Formalism_FourierDecayAlt_TL_act_e1Vec
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_d7.hex_23.Thm_Formalism_FourierDecayAlt_P_JCTx5_wordOK_of
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_df.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_cmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Finset MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution : TopLiftOfParts := by
  intro hW hC hId hF hCap hA hX
  refine ⟨11, by norm_num, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 h1 h2 hD
  obtain ⟨hAH, hcst, hpoly⟩ := hA Wp Wq P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 hD
  obtain ⟨cm, c0, ca, cs, cmul⟩ := hC Wp Wq P Bs
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hF Wp Wq P Bs X L hD.2.2.1
  have hx := hX Wp Wq P Bs X μ L st l0 hD
  have hS : LiftSys L st (2 * P.r + P.k + 1) (Lifts P Bs) :=
    { mono := fun h h' => cm _ _ _ _ _ h h'
      zero := c0
      add := ca _ _ _ _
      smul := fun z => cs _ _ _ z
      one := f1
      mul := cmul _ _ _ _ _ _
      fns := ⟨f2, f3, f4, f5, f6, f7, f8⟩
      x := fun Y _ => hx Y
      xi := fun Y hY _ => by
        obtain ⟨p, hp⟩ := hpoly Y hY
        rw [hp]
        have hpow : ∀ n : ℕ, Lifts P Bs 0 0 (st.x Y ^ n) := fun n => by
          induction n with
          | zero => rw [pow_zero]; exact f1
          | succ n ih => rw [pow_succ]; simpa using cmul _ _ _ _ _ _ ih (hx Y)
        refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun n a => ?_)
        · rw [map_add]; exact ca _ _ _ _ hp hq
        · rw [Polynomial.aeval_monomial, ← Algebra.smul_def]; exact cs _ _ _ a (hpow n)
      cap := fun Y hY => by rw [← hcst Y hY]; exact hCap Wp Wq P Bs X μ L st l0 hD Y }
  have key : ∀ w : List C.Letter, KB.CutWord P l0 w → ∀ e : Wd.Ix (Fin w.length),
      Lifts P Bs (w.length * (2 * P.r + P.k + 1)) (11 * w.length * (P.r + 1) * (2 * P.r + P.k + 1))
        (((Fr.ofWord L st (D.positionted w)).F * P5.bTall L (D.positionted w)) e e1) := by
    intro w hw e
    have hok := Formalism.FourierDecayAlt.P.JCTx5.wordOK_of P Bs.z Bs.z' Bs.π Bs.π' st l0 hD.1.1 h1 h2 hD.2.2.2.2.1 hD.2.2.2.2.2.1 w hw.1 hw.2
    have := hW _ (Fin w.length) P.r (2 * P.r + P.k + 1) L st (Lifts P Bs) (D.positionted w) hAH hS (by omega) hok.1 e
    have hl : (D.positionted w).length = w.length := by simp [D.positionted]
    rw [hl] at this
    exact this
  choose nf fib Dop hfib hIn hRad using key
  obtain ⟨D1, hD1, hD1'⟩ := hId P.k P.r Wp Wq Bs
  refine ⟨⟨fun w e F => if hw : w ≠ [] ∧ KB.CutWord P l0 w then B.opApply (Dop w hw.2 e) F else F,
    fun e F => by simp⟩, ?_, ?_⟩
  · intro w hw F hF Φ hΦ e
    rw [act_e1Vec]
    by_cases hn : w = []
    · subst hn
      have h1' : D.positionted ([] : List C.Letter) = [] := by simp [D.positionted]
      have h2' : P5.bTall L ([] : List (Wd.Letter ℂ (Fin ([] : List C.Letter).length))) = 1 := by
        simp [P5.bTall, P5.bTl, Wd.bT]
      simp only [ne_eq, not_true_eq_false, false_and, dite_false]
      rw [h1', h2', mul_one]
      have h3 : (Fr.ofWord L st ([] : List (Wd.Letter ℂ (Fin ([] : List C.Letter).length)))).F e e1 = 1 := by
        change (1 : Wd.SlopeTestRemainingChoices (Fin 0) _) e e1 = 1
        rw [Matrix.one_apply, if_pos (funext fun i => i.elim0)]
      rw [h3]
      exact hΦ
    · simp only [dif_pos (And.intro hn hw)]
      exact hRad w hw e F hF Φ hΦ
  · intro w hw e
    by_cases hn : w = []
    · subst hn
      refine ⟨0, fun j => j.elim0, 0, 0, D1, fun j => j.elim0, hD1, by simp, by simp, fun F g _ => ?_⟩
      simp only [ne_eq, not_true_eq_false, false_and, dite_false]
      rw [hD1']
    · refine ⟨nf w hw e, fib w hw e, _, _, Dop w hw e, hfib w hw e, hIn w hw e, ?_, ?_, fun F g _ => ?_⟩
      · push_cast; nlinarith [show (0 : ℝ) ≤ (w.length : ℝ) * (2 * P.r + P.k + 1) by positivity]
      · push_cast; exact le_of_eq (by ring)
      · simp only [dif_pos (And.intro hn hw)]
end Formalism.FourierDecayAlt.TL
