-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T04:03:25.283098+00:00
-- url     : https://prove2.me/submissions/2a4622e6-2488-434e-be32-a1e1c85e63c0

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_ca.hex_9c.Def_RNotes_P2M_PartI_entry_9_3_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_2`

Title: Triangular false theta transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.2, p. 229, eq. (9.3.2).
Follows from: two confluent (Euler × q-binomial) double sums, following
`RNotes/PartI/Chapter11/Entry_11_3_4.lean`.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (q ^ ((n * n) + n))) * (qPoch q (q ^ 2) n)) / (qPoch (-q) q ((2 * n) + 1)))) ∧
    Summable (fun n : ℕ => (((-1 : ℂ) ^ n) * (q ^ ((n * (n + 1)) / 2)))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (q ^ ((n * n) + n))) * (qPoch q (q ^ 2) n)) / (qPoch (-q) q ((2 * n) + 1)))) = (∑' n : ℕ, (((-1 : ℂ) ^ n) * (q ^ ((n * (n + 1)) / 2)))) := by
  change Summable (e932L q) ∧ Summable (e932R q) ∧
    (∑' n : ℕ, e932L q n) = (∑' n : ℕ, e932R q n)
  exact e932_main q hq

