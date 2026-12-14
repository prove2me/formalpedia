-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_8_2_23
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:37.877566+00:00
-- url     : https://prove2.me/submissions/6b5aeacc-1b27-4d1d-abf8-7151514ebaf6

import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_6d.hex_a3.Def_RNotes_P2M_PartI_equation_8_2_23_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_8_2_23`

Title: Signed modified denominator limit.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Theorem (8.2.23), p. 210, eq. (8.2.23).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (a : ℂ) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) :
    Filter.Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q a (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds ((1 / 3 : ℂ) * (-w) ^ (epsilon + 1) * (1 - w ^ 2) * ((1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q - (1 - a * w) * w ^ (epsilon - 1) * qPochInf (w * q) q) * qPochInf q (q ^ 3))) := by
  rcases e8223_roots w hw hw1 with h | h
  · subst w
    exact e8223_canonical q hq a epsilon he
  · subst w
    exact e8223_conjugate q hq a epsilon he
