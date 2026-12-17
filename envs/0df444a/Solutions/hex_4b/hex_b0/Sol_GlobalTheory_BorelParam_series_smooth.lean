-- Prove2me | solution 1 for GlobalTheory.BorelParam.series_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:08:47.491594+00:00
-- url     : https://prove2.me/submissions/1ac45112-b0e2-45e6-8e36-1311a4d8e94d

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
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
open Filter Topology Set Function
open scoped ContDiff
open GlobalTheory GlobalTheory.BorelParam
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace GlobalTheory.BorelParam
theorem _root_.solution [CompleteSpace G] (h : ℕ → E → G) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (B : ℕ → ℕ → ℝ)
    (hB : ∀ k i x, ‖iteratedFDeriv ℝ k (h i) x‖ ≤ B k i)
    (hB2 : ∀ k i, k < i → B k i ≤ (1 / 2 : ℝ) ^ i) :
    ContDiff ℝ ∞ (fun x => ∑' i, h i x) ∧ ∀ (k : ℕ) x w,
      iteratedFDeriv ℝ k (fun x => ∑' i, h i x) x w = ∑' i, iteratedFDeriv ℝ k (h i) x w := by
  have hv : ∀ k, Summable (B k) := by
    intro k
    rw [← summable_nat_add_iff (k + 1)]
    refine Summable.of_nonneg_of_le (fun i => (norm_nonneg _).trans (hB k _ 0))
      (fun i => hB2 k (i + (k + 1)) (by omega)) ?_
    exact (summable_nat_add_iff (k + 1)).mpr summable_geometric_two
  refine ⟨contDiff_tsum (N := ⊤) hh (fun k _ => hv k) (fun k i x _ => hB k i x), fun k x w => ?_⟩
  have hs : Summable (fun i => iteratedFDeriv ℝ k (h i) x) :=
    Summable.of_norm_bounded (hv k) (fun i => hB k i x)
  rw [iteratedFDeriv_tsum_apply (N := ⊤) hh (fun k _ => hv k) (fun k i x _ => hB k i x)
    (by exact_mod_cast le_top)]
  exact ContinuousMultilinearMap.tsum_eval hs w
end GlobalTheory.BorelParam
