-- Prove2me | solution 1 for GlobalTheory.LogMean.LogBallBd.shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:51.360478+00:00
-- url     : https://prove2.me/submissions/f60e677f-f312-4501-96dc-cf621fb9d114

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.LogMean
namespace GlobalTheory.LogMean
namespace LogBallBd
theorem _root_.solution {E : Type} [PseudoMetricSpace E] [MeasureSpace E] {f : E → ℝ} {x₀ : E} {k : ℕ}
    (h : LogBallBd f x₀ k) {ε : ℝ} (hε : 0 < ε) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall x₀ δ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
        IntegrableOn f (Metric.ball x ρ) ∧ ∫ y in Metric.ball x ρ, f y ≤ C * ρ ^ k * (1 + Real.log (1 / ρ)) := by
  obtain ⟨δ, C, hδ, hC, h⟩ := h
  refine ⟨min δ ε, C, lt_min hδ hε, min_le_right _ _, hC, fun x hx ρ hρ hρδ => ?_⟩
  exact h x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx) ρ hρ (hρδ.trans (min_le_left _ _))
end LogBallBd
end GlobalTheory.LogMean
