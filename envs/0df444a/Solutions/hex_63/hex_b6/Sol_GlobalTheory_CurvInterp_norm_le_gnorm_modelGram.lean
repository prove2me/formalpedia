-- Prove2me | solution 1 for GlobalTheory.CurvInterp.norm_le_gnorm_modelGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:12:26.49385+00:00
-- url     : https://prove2.me/submissions/d6ea2266-7152-4362-b565-40aa77342442

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_4d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNorm
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_CurvInterp_modelWeight_bounds
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_4b.hex_e0.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_ball_zero_iff
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5e.hex_a2.Thm_GlobalTheory_CurvInterp_form_modelGram
import Theorems.hex_ad.hex_86.Thm_GlobalTheory_CurvInterp_modelGram_posSemidef
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
namespace GlobalTheory.CurvInterp
theorem _root_.solution : ∀ (e m : ℕ) (σ : Fin m → Option (Fin e)) (z : Fin e → ℂ),
    z ∈ punct σ (1 / 2) → ∀ ξ : Fin e → ℂ, ‖ξ‖ ≤ GlobalTheory.HermFrame.gnorm (modelGram σ z) ξ := by
  classical
  intro e m σ z hz ξ
  have hsq := GlobalTheory.HermFrame.gnorm_sq (modelGram_posSemidef σ z) ξ
  rw [form_modelGram, GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.modelAt] at hsq
  have hterm : ∀ k, ‖ξ k‖ ^ 2 ≤ (if ∃ i, σ i = some k then ‖ξ k‖ ^ 2 / (‖z k‖ ^ 2 * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf (z k) ^ 2)
      else ‖ξ k‖ ^ 2) := by
    intro k
    split_ifs with hk
    · obtain ⟨i, hi⟩ := hk
      have hzk : ‖z k‖ < 1 := (norm_le_pi_norm z k).trans_lt
        ((mem_ball_zero_iff.1 hz.1).trans (by norm_num))
      obtain ⟨ha, hb⟩ := modelWeight_bounds (hz.2 i k hi) hzk
      exact le_div_self (sq_nonneg _) ha hb
    · exact le_rfl
  have hnn : ∀ k, 0 ≤ (if ∃ i, σ i = some k then ‖ξ k‖ ^ 2 / (‖z k‖ ^ 2 * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf (z k) ^ 2)
      else ‖ξ k‖ ^ 2) := fun k => (sq_nonneg _).trans (hterm k)
  refine (pi_norm_le_iff_of_nonneg (GlobalTheory.HermFrame.gnorm_nonneg _ _)).2 fun k => ?_
  have hk2 : ‖ξ k‖ ^ 2 ≤ GlobalTheory.HermFrame.gnorm (modelGram σ z) ξ ^ 2 := by
    rw [hsq]
    exact (hterm k).trans (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (GlobalTheory.HermFrame.gnorm_nonneg _ _) two_ne_zero).1 hk2
end GlobalTheory.CurvInterp
