-- Prove2me | solution 1 for GlobalTheory.CurvInterp.norm_deriv_le_of_norm_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:21:15.848479+00:00
-- url     : https://prove2.me/submissions/29f792dc-ef1f-410f-a6e5-25cd6c67ec50

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricPuncturedPolydiscBounds
import Definitions.hex_49.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydisc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open Complex Metric Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
namespace GlobalTheory.CurvInterp
theorem _root_.solution {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball 0 δ)) (h1 : ∀ ζ ∈ ball (0 : ℂ) δ, ‖f ζ‖ < 1) :
    ‖deriv f 0‖ ≤ 2 / δ := by
  refine Complex.norm_deriv_le_div_of_mapsTo_ball hf (fun ζ hζ => ?_) hδ
  rw [mem_closedBall, dist_eq_norm]
  have h0 := h1 0 (mem_ball_self hδ)
  calc ‖f ζ - f 0‖ ≤ ‖f ζ‖ + ‖f 0‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith [h1 ζ hζ]
end GlobalTheory.CurvInterp
