-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:51.35661+00:00
-- url     : https://prove2.me/submissions/66a3b0dd-8968-4bda-a0cb-2baf611ff4a3

import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_f7.hex_c4.Def_RNotes_P2M_PartI_theorem_13_6_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_6_1`

Title: Sharper K-infinity zero bracket.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.6.1, p. 295, eq. (13.6.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (N : ℕ) (hN : 0 < N) :
    -(q ^ (2 * N))⁻¹ < ch13KInfRoot q N ∧
    ch13KInfRoot q N < -(q ^ (2 * N - 1))⁻¹ ∧
    ch13KInf (q : ℂ) (ch13KInfRoot q N : ℂ) = 0 := by
  exact theorem_13_6_1_core q hq0 hq1 N hN
