-- Prove2me | solution 1 for ElliottHalberstam.sum_weighted_comm
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.403675+00:00
-- url     : https://prove2.me/submissions/d39d68b2-5284-4641-bff4-5633ac96178e

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
theorem solution {T : Type*} (S : Finset ℕ) (T' : Finset T) (w : ℕ → ℝ) (c : T → ℝ)
    {β : ℕ → Type*} (s : ∀ q, Finset (β q)) (g : T → ∀ q, β q → ℝ) :
    ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ =
      ∑ t ∈ T', c t * ∑ q ∈ S, w q * ∑ χ ∈ s q, g t q χ := by
  calc ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ
      = ∑ q ∈ S, ∑ t ∈ T', c t * (w q * ∑ χ ∈ s q, g t q χ) := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← mul_sum]; ring
    _ = ∑ t ∈ T', ∑ q ∈ S, c t * (w q * ∑ χ ∈ s q, g t q χ) := sum_comm
    _ = _ := sum_congr rfl fun t _ ↦ by rw [mul_sum]
