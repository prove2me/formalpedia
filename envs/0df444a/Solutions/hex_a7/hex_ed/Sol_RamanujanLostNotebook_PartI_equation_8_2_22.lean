-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_8_2_22
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:35.155483+00:00
-- url     : https://prove2.me/submissions/c5ebadd3-2716-49d9-8e44-68e3df54f66f

import Definitions.hex_1e.hex_1a.Def_RNotes_P2M_PartI_equation_8_2_22_aux
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_8_2_22`

Title: Signed modified numerator limit.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Theorem (8.2.22), p. 209, eq. (8.2.22).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (a : ℂ) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) :
    Filter.Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08P q a (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds ((1 / 3 : ℂ) * (-w) ^ epsilon * (1 - w ^ 2) * ((1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q - (1 - a * w) * w ^ (epsilon + 1) * qPochInf (w * q) q) * qPochInf (q ^ 2) (q ^ 3))) := by
  rcases e8222_roots w hw hw1 with h | h
  · subst w
    exact e8222_canonical q hq a epsilon he
  · subst w
    exact e8222_conjugate q hq a epsilon he
