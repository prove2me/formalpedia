-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.example_13_7_z1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:27.541895+00:00
-- url     : https://prove2.me/submissions/1faeae52-d486-4ee5-bf9d-678861a893fd

import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_45.hex_80.Def_RNotes_P2M_PartI_example_13_7_z1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.example_13_7_z1`

Title: Normalized small-zero expansion 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 1.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 2 * ch13KInfRoot q 1 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 1 + (1 : ℝ) * q ^ 2 + (-2 : ℝ) * q ^ 3 + (4 : ℝ) * q ^ 4))
      (fun q : ℝ => q ^ 5) := by
  exact c137_main
