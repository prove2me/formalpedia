-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:23.467731+00:00
-- url     : https://prove2.me/submissions/98db3fbe-e77d-40a3-aa0f-3000c9680059

import Definitions.hex_02.hex_a9.Def_RamanujanLostNotebook_PartI_ch06_ch6Coeff
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_15.hex_6f.Def_RNotes_P2M_PartI_entry_6_2_4_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_4`

Title: Triangular weighting of reciprocal-product coefficients.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.4, p. 148, eq. (6.2.15)–(6.2.16).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    (∀ x : ℂ, ‖a * x‖ < 1 → ‖b * x‖ < 1 →
      HasSum (fun n : ℕ => ch6Coeff a b q n * x ^ n)
        (1 / (qPochInf (a * x) q * qPochInf (b * x) q))) ∧
    HasSum (fun n : ℕ => ch6Coeff a b q n * q ^ (n * (n + 1) / 2))
      (ch6P a b 0 q) := by
  exact ⟨fun x hax hbx => e624_part1 a b q hq x hax hbx, e624_part2 a b q hq hb⟩
