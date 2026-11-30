-- Prove2me | solution 1 for GlobalTheory.AdaptedChart.rescale_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:19.470849+00:00
-- url     : https://prove2.me/submissions/0c3a06cb-0b44-471c-b156-0121f914934f

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_AdaptedChart_aff_apply
import Theorems.hex_b1.hex_76.Thm_GlobalTheory_AdaptedChart_mem_ball_aff
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.AdaptedChart
theorem _root_.solution (ψ : OpenPartialHomeomorph Y (Fin D → ℂ)) (c : Fin D → ℂ) {δ : ℝ}
    (hδ : 0 < δ) : (rescale ψ c δ hδ.ne').source = ψ.source ∩ ψ ⁻¹' ball c δ := by
  ext y
  have : y ∈ (rescale ψ c δ hδ.ne').source ↔ y ∈ ψ.source ∧ (δ : ℂ)⁻¹ • (ψ y - c) ∈ ball 0 1 := by
    simp [rescale, aff_apply]
  rw [this, mem_ball_aff hδ]; rfl
end GlobalTheory.AdaptedChart
