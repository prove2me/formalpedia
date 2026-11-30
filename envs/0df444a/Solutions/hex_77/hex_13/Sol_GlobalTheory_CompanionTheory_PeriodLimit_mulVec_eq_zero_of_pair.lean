-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PeriodLimit.mulVec_eq_zero_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:43.071241+00:00
-- url     : https://prove2.me/submissions/314a403a-9f5d-40b4-a080-2c5bcce4af03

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
    (h : (B.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) (h0 : v ⬝ᵥ (B *ᵥ v) = 0) :
    B *ᵥ v = 0 := by
  have := (h.dotProduct_mulVec_zero_iff (fun k => (v k : ℝ))).1 (by rw [cast_pair, h0]; simp)
  ext k
  have h1 := congrFun this k
  have h2 : ((B.map (fun x : ℤ => (x : ℝ))) *ᵥ (fun k => (v k : ℝ))) k
      = (((B *ᵥ v) k : ℤ) : ℝ) := by
    simp [mulVec, dotProduct]
  rw [h2, Pi.zero_apply] at h1
  exact_mod_cast h1
end GlobalTheory.CompanionTheory.PeriodLimit
