-- Prove2me | solution 1 for RabinDifficulty.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:16:18.794488+00:00
-- url     : https://prove2.me/submissions/50c32609-67c9-4a8a-b52e-b1a4d50690cf

import Mathlib
import Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder
open RabinDifficulty

open PostSystem

/-- Theorem 1 (p. 9, PDF 12): for every measure on proofs and every computable `f`, `f ⊀ f`. -/
theorem solution (m : ProofMeasure) (f : ℕ → ℕ) (hf : PostComputable f) :
    ¬ Harder m f f := by
  rintro ⟨_, M, ω', hM, h⟩
  obtain ⟨n₀, hn₀⟩ := h M ω' hM
  exact lt_irrefl _ (hn₀ (n₀ + 1) (Nat.lt_succ_self n₀))


