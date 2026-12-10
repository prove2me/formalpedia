-- Prove2me | solution 1 for GlobalTheory.T.jet_smooth_of_invertible_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:09.128224+00:00
-- url     : https://prove2.me/submissions/2faccfce-e356-4b8f-8f08-e7de60b655e4

import Mathlib
import Definitions.hex_8f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetric
import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetricStatement
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ChernReg_contDiffOn_jet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ), IsOpen U → (∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U) → (∀ v ∈ U, IsUnit (b v).det) → ∀ n, ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b n) (U ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d))) := by
  first | exact @GlobalTheory.ChernReg.contDiffOn_jet | exact GlobalTheory.ChernReg.contDiffOn_jet | (intros; apply GlobalTheory.ChernReg.contDiffOn_jet <;> assumption)
end _root_.GlobalTheory.T
