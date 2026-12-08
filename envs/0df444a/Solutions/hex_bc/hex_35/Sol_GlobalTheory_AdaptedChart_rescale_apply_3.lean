-- Prove2me | solution 3 for GlobalTheory.AdaptedChart.rescale_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:03.797103+00:00
-- url     : https://prove2.me/submissions/5a173fb4-33b2-413c-9bc9-fcb583b5b5f5

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
theorem solution (ψ : OpenPartialHomeomorph Y (Fin D → ℂ)) (c : Fin D → ℂ) (δ : ℝ)
    (hδ : δ ≠ 0) (y : Y) : rescale ψ c δ hδ y = (δ : ℂ)⁻¹ • (ψ y - c) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
