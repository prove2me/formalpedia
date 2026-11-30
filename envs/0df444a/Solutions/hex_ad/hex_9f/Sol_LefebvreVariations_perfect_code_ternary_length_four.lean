-- Prove2me | solution 1 for LefebvreVariations.perfect_code_ternary_length_four
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:42:01.010853+00:00
-- url     : https://prove2.me/submissions/5e9db1e7-3d1a-4dda-b20e-62ba0a999469

import Mathlib

theorem solution :
    ∃ (C : Finset (Fin 4 → Fin 3)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ ∑ i, if x i ≠ y i then 1 else 0) ∧
      (Finset.univ (α := Fin 4 → Fin 3)).card ≤ C.card * (1 + 4 * (3 - 1)) :=
  ⟨({![0, 0, 0, 0], ![0, 1, 1, 2], ![0, 2, 2, 1], ![1, 0, 1, 1], ![1, 1, 2, 0], ![1, 2, 0, 2], ![2, 0, 2, 2], ![2, 1, 0, 1], ![2, 2, 1, 0]} : Finset (Fin 4 → Fin 3)), by decide +kernel, by decide +kernel⟩
