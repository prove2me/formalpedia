-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:35.312308+00:00
-- url     : https://prove2.me/submissions/bb45558a-69cb-4aeb-b1dc-09cb595b4b9d

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_7f.hex_dc.Def_RNotes_P2M_PartI_entry_1_9_1_p01_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_1_p01`

Title: U1, V1 dissection component 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 39, eq. (1.9.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((thetaPhi ((-(Complex.exp (((Real.log q : ℂ) / 5)))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) = ((1 + ((((-2) * (Complex.exp (((Real.log q : ℂ) / 5)))) * (ramanujanTheta ((-((q : ℂ) ^ 3))) ((-((q : ℂ) ^ 7))))) / (thetaPhi ((-((q : ℂ) ^ 5)))))) + (((2 * ((Complex.exp (((Real.log q : ℂ) / 5))) ^ 4)) * (ramanujanTheta ((-(q : ℂ))) ((-((q : ℂ) ^ 9))))) / (thetaPhi ((-((q : ℂ) ^ 5)))))) := by
  exact e191p01_main q h0 h1
