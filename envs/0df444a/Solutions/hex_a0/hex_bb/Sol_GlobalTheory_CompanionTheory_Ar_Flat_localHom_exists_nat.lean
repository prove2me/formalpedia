-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.localHom_exists_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:34.119798+00:00
-- url     : https://prove2.me/submissions/81105246-ba18-40fe-ba72-215506dc3c9c

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [CommGroup A]
  {ρ : ℝ} {e₀ : V → A}
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (hρ : 0 < ρ) (r : ℝ) : ∃ N : ℕ, 0 < N ∧ r < N * ρ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r / ρ)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [div_lt_iff₀ hρ] at hn
  push_cast
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Flat
