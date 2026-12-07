-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.nFTopFormAllS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:57:24.495937+00:00
-- url     : https://prove2.me/submissions/c4c15b52-d194-4ef5-848c-2f787825f472

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_f4.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFFormIdS
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_75.hex_34.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_Gpow_smul
import Theorems.hex_47.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutBP_fpm_id
import Theorems.hex_0c.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_fpm_id
import Theorems.hex_be.hex_54.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHypS_monoC
import Theorems.hex_b5.hex_77.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHyp_monoC
import Theorems.hex_d9.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutBP_normal_form_compact_support_holds
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_53.hex_86.Thm_Formalism_FourierDecayAlt_P_limit_of_module_forms
import Theorems.hex_05.hex_f2.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hH2
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hMeas : TopDMeasCpt) (hApx : NFApxDomAllS) : NFTopFormAllS := by
  intro hA Cb
  obtain ⟨C1, H1⟩ := Formalism.FourierDecayAlt.P.limit_of_module_forms Cb
  obtain ⟨C2, H2⟩ := hApx Cb
  refine ⟨max C1 C2, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH w hw hN ε hε
  have hH1 := nfHyp_monoC hH.1 (le_max_left C1 C2)
  have hH2 := nfHypS_monoC hH (le_max_right C1 C2)
  obtain ⟨hχ, hCb, hf, hfA, hthr, -⟩ := hH1
  set F' := TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀ with hF'
  have hF'ck : B.CkOn ⊤ (B.GV P.k P.r) F' := by
    rw [hF', fpm_id]
    exact ckOn_Gpow_smul _ _ p₀ hf
  obtain ⟨hcpt, hlim⟩ := H1 Wp Wq P p F' χ ε (A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ)) N (cutN P.k P.r) hCb hχ hε
    hF'ck (inCC_fpm_id p p₀ hfA) hthr (fun _ _ => rfl)
  set H := D.cutF p.T.base χ F' ε with hHdef
  have hcpt' : ∀ n, KB.CptCoef p.T.base (apx H n) := hcpt
  have hform : ∀ n, (p.RR (apx H n) 0 w [] []).re = ∫ c, topD p (apx H n) w c := fun n =>
    normal_form_compact_support_holds hA Wp Wq P p (apx H n) Y w Cb hCb (hcpt' n) hw
      (hMeas Wp Wq P p (apx H n) w Cb hCb (hcpt' n) hw.1)
  have hlim0 : Tendsto (fun n => ∫ c, topD p (apx H n) w c) atTop (𝓝 (p.RR H 0 w [] []).re) := by
    have := (Complex.continuous_re.tendsto _).comp (hlim 0 w hw.1 hN [] [])
    refine this.congr fun n => ?_
    exact hform n
  have hptw : ∀ c, Tendsto (fun n => topD p (apx H n) w c) atTop (𝓝 (topD p H w c)) := by
    intro c
    unfold topD TBB.Ew TBB.NP
    exact (Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.mul (hlim (P.r + 1) w hw.1 hN (TBB.bigPt P.r c) (TBB.bigPt P.r c)))
  obtain ⟨h, hint, hb⟩ := H2 Wp Wq P p f A₀ p₀ χ Y N hH2 w hw hN ε hε
  have hdct : Tendsto (fun n => ∫ c, topD p (apx H n) w c) atTop (𝓝 (∫ c, topD p H w c)) :=
    tendsto_integral_of_dominated_convergence h
      (fun n => hMeas Wp Wq P p (apx H n) w Cb hCb (hcpt' n) hw.1) hint hb
      (Filter.Eventually.of_forall hptw)
  exact tendsto_nhds_unique hlim0 hdct
end Formalism.FourierDecayAlt.P.CutBP
