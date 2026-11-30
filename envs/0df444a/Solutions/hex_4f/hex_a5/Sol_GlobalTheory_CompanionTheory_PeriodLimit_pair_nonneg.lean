-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PeriodLimit.pair_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:38:51.399032+00:00
-- url     : https://prove2.me/submissions/681d6777-994e-446b-b82a-3f7392017d12

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
import Theorems.hex_9e.hex_48.Thm_GlobalTheory_CompanionTheory_PeriodLimit_cast_pair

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
theorem _root_.solution {g : ℕ} {B : Matrix (Fin g) (Fin g) ℤ}
    (h : (B.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) : 0 ≤ v ⬝ᵥ (B *ᵥ v) := by
  have := h.dotProduct_mulVec_nonneg (fun k => (v k : ℝ))
  rw [cast_pair] at this
  exact_mod_cast this
end GlobalTheory.CompanionTheory.PeriodLimit
