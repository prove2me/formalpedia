-- Prove2me | solution 1 for GlobalTheory.T.holomorphic_vanishing_divisible_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:36.260025+00:00
-- url     : https://prove2.me/submissions/88de871f-41a6-4b0e-b863-cbcf2b2df1b9

import Mathlib
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
import Theorems.hex_c5.hex_13.Thm_GlobalTheory_CoordDivision_hadamard_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (h : (Fin e → ℂ) → ℂ) (z0 : Fin e → ℂ) (r : ℝ) (k : Fin e), 0 < r → z0 k = 0 → AnalyticOnNhd ℂ h (Metric.ball z0 r) → (∀ z ∈ Metric.ball z0 r, z k = 0 → h z = 0) → ∃ g : (Fin e → ℂ) → ℂ, ContDiffOn ℝ ∞ g (Metric.ball z0 r) ∧ g z0 = fderiv ℂ h z0 (Pi.single k 1) ∧ ∀ z ∈ Metric.ball z0 r, h z = z k * g z := by
  first | exact @GlobalTheory.CoordDivision.hadamard_coord | exact GlobalTheory.CoordDivision.hadamard_coord | (intros; apply GlobalTheory.CoordDivision.hadamard_coord <;> assumption)
end _root_.GlobalTheory.T
