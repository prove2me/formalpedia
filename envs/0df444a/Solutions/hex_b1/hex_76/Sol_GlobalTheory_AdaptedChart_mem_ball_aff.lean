-- Prove2me | solution 1 for GlobalTheory.AdaptedChart.mem_ball_aff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:07:30.584518+00:00
-- url     : https://prove2.me/submissions/1627d845-c3b0-40c9-aab6-f02ce0a9698d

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
namespace GlobalTheory.AdaptedChart
theorem _root_.solution {c z : Fin D → ℂ} {δ : ℝ} (hδ : 0 < δ) :
    (δ : ℂ)⁻¹ • (z - c) ∈ ball (0 : Fin D → ℂ) 1 ↔ z ∈ ball c δ := by
  rw [mem_ball, mem_ball, dist_zero_right, dist_eq_norm, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hδ, inv_mul_lt_iff₀ hδ, mul_one]
end GlobalTheory.AdaptedChart
