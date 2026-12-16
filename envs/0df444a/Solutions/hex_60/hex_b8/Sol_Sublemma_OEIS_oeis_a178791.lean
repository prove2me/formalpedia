-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a178791
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:57.379483+00:00
-- url     : https://prove2.me/submissions/0cae0052-c7e0-4692-aa48-802ebe2af06a

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Basic
import Definitions.hex_f6.hex_d7.Def_Sublemma_Defs_oeis_a178791

set_option autoImplicit false

open Sublemma.Defs.oeis_a178791
open Problem

theorem solution : ¬ ((∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ weightedSum n) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      a p ≡ (p : ℤ) * legendreSym 3 p [ZMOD (p : ℤ) ^ 3]) ∧
    (∀ p : ℕ, ∀ x y : ℤ, p.Prime → p % 3 = 1 → (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
      altSum p ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p % 3 = 2 →
      altSum p ≡ 0 [ZMOD (p : ℤ) ^ 2])) := by
  intro h

  have hk := h.2.1 5

  revert hk
  decide
