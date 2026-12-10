-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_7_2_1_least
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:23:12.580596+00:00
-- url     : https://prove2.me/submissions/00619ecb-2dbd-4c77-a6ea-c566c78aa9d8

import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_b9.hex_28.Def_RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_ec.hex_37.Def_RNotes_P2M_PartI_theorem_7_2_1_least_aux
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_7_2_1_least`

Title: Least even-indexed term.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem 7.2.1, p. 181, eq. (7.2.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k)
    (hχ : ch07Primitive k χ) (hodd : χ (k - 1) = -1) :
    (∀ x : ℝ, 0 < x → 0 < ch07LeastTerm k χ x ∧
      ∃ n : ℕ, ch07LeastTerm k χ x =
        ch07Coefficient k χ (2 * n + 2) * x ^ (2 * n + 2)) ∧
    Filter.Tendsto
      (fun x : ℝ => ch07LeastTerm k χ x /
        ((k : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
          Real.exp (-4 * Real.pi ^ 2 / ((k : ℝ) * x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  exact Ch721.e721least hk hχ.1
