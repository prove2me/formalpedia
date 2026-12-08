-- Prove2me | solution 1 for RabinDifficulty.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:16:16.690504+00:00
-- url     : https://prove2.me/submissions/7cc61aca-f68d-4b99-a6f9-e6982ebd68ed

import Mathlib
import Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder
open RabinDifficulty

open PostSystem

/-- Theorem 2 (p. 9, PDF 12): if `g ≺ f` and `f ≺ h` then `g ≺ h` (every measure on proofs). -/
theorem solution (m : ProofMeasure) (g f h : ℕ → ℕ) (hgf : Harder m g f)
    (hfh : Harder m f h) : Harder m g h := by
  obtain ⟨_, M, ω', hM, hgf'⟩ := hgf
  obtain ⟨hh, M₂, ω₂, hM₂, hfh'⟩ := hfh
  refine ⟨hh, M, ω', hM, ?_⟩
  intro L ω hL
  obtain ⟨n₁, hn₁⟩ := hfh' L ω hL
  obtain ⟨n₀, hn₀⟩ := hgf' M₂ ω₂ hM₂
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  exact lt_trans (hn₀ n (lt_of_le_of_lt (le_max_left _ _) hn))
    (hn₁ n (lt_of_le_of_lt (le_max_right _ _) hn))


