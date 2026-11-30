-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PeriodLimit.im_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:00.18999+00:00
-- url     : https://prove2.me/submissions/a1c5b987-cac0-4c26-8517-76fb1ebed1c0

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit
namespace GlobalTheory.CompanionTheory.PeriodLimit
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ) (k : Fin g) :
    ((A.map Complex.im) *ᵥ (fun k => (v k : ℝ))) k
      = ((((fun k => (u k : ℂ)) + A *ᵥ (fun k => (v k : ℂ)) : Fin g → ℂ)) k).im := by
  simp [mulVec, dotProduct]
end GlobalTheory.CompanionTheory.PeriodLimit
