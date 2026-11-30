-- Prove2me | solution 1 for CompanionTheory.Lime.T3.hs_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:00:45.198169+00:00
-- url     : https://prove2.me/submissions/7f6ddca3-13b5-4891-91ba-085d94583e09

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open scoped Matrix.Norms.Frobenius
namespace CompanionTheory.Lime.T3
theorem _root_.solution {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ} {s : ℝ} (h : ∀ i j, ‖u i j‖ ≤ s) : hs u ≤ (n * s) ^ 2 := by
  unfold hs
  calc ∑ i, ∑ j, ‖u i j‖ ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, s ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = (n * s) ^ 2 := by simp; ring
end CompanionTheory.Lime.T3
