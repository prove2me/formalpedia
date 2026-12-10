-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:54.364115+00:00
-- url     : https://prove2.me/submissions/6d1f575d-a2bf-4ec5-8699-7cc2ced4a14b

import Definitions.hex_9c.hex_b6.Def_RNotes_PartI_Chapter15_Entry_15_6_3_d2
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1f.hex_19.Def_RNotes_PartI_Chapter15_Entry_15_6_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_4_1`

Title: Derivative of the Rogers–Ramanujan product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.4.1, p. 334, unnumbered.
Follows from: only in part, from `RNotes.PartI.Chapter15.Entry_15_6_3.u_deriv`. `u_deriv : HasDerivAt u (dU q) q` for domain q, with dU q = u q * K q / 5 and K q = f q ^ 5 / (q * f (q ^ 5)), is the same derivative formula as the node (u/(5q) * f^5/f(q^5)); a duplicate private copy sits in Entry_15_7_2. Mathematically identical, but private, so a bridge cannot cite it. Confidence high on the mathematics.
Difference: The rnote declaration is `private` (in Entry_15_6_3, and again privately in Entry_15_7_2), so a bridge cannot refer to it; it must be made public or reproved.
Difference: Form: rnote `dU q = u q * (f q ^ 5 / (q * f (q ^ 5))) / 5` versus node `ch15U q / (5 * q) * ch15F q ^ 5 / ch15F (q ^ 5)`: equal by field arithmetic.
Difference: rnote `u`, `f` (Chapter 15 statement layer) versus platform `ch15U`, `ch15F`: same formulas up to cast placement.
Difference: Domain: rnote `domain q` = 0 < q < 1, same as the node.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt ch15U (ch15U q / (5 * q) * ch15F q ^ 5 / ch15F (q ^ 5)) q := by
  have hu : ch15U = RNotes.PartI.Chapter15.u := by
    funext t
    rfl
  have hf : ch15F = RNotes.PartI.Chapter15.f := by
    funext t
    rfl
  rw [hu, hf]
  exact RNotes.PartI.Chapter15.Entry_15_6_3.u_deriv_quotient ⟨hq0, hq1⟩
