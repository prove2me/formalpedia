-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T02:04:15.040919+00:00
-- url     : https://prove2.me/submissions/690ce571-3461-4899-b1ea-2590c09e3585

import Definitions.hex_cb.hex_12.Def_RNotes_P2M_PartI_cubic_cf_dissection_r2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_3_1_b`

Title: Cubic modular relation b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.3.1, p. 95, eq. (3.3.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03CubicConverges r) ∧
    (ch03CubicConverges (r ^ 2)) ∧
    (ch03Cubic r ^ 2 + 2 * ch03Cubic (r ^ 2) ^ 2 * ch03Cubic r - ch03Cubic (r ^ 2) = 0) := by
  exact ⟨(entry_3_3_1_a r hr).1, converges_square_parameter r hr, entry_3_3_4 r hr⟩
