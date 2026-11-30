-- Prove2me | solution 1 for GlobalTheory.AdaptedChart.rescale_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:59.770274+00:00
-- url     : https://prove2.me/submissions/8ae60fb3-ad3e-4cdd-b893-101c533e5fec

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_AdaptedChart_aff_symm_apply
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
theorem _root_.solution (ψ : OpenPartialHomeomorph Y (Fin D → ℂ)) (c : Fin D → ℂ) (δ : ℝ)
    (hδ : δ ≠ 0) (w : Fin D → ℂ) : (rescale ψ c δ hδ).symm w = ψ.symm ((δ : ℂ) • w + c) := by
  simp [rescale, aff_symm_apply]
end GlobalTheory.AdaptedChart
