-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_8_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:09.700397+00:00
-- url     : https://prove2.me/submissions/4cdaaa27-c66b-4f2c-9494-363f1a7b3427

import Definitions.hex_5c.hex_a8.Def_RNotes_PartI_Chapter15_Entry_15_8_1_d2
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c7.hex_16.Def_RamanujanLostNotebook_PartI_ch15_ch15V14
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_b0.hex_52.Def_RNotes_PartI_Chapter15_Entry_15_8_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_8_4`

Title: Differential equation on the increasing order-14 branch.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.8.4, p. 358, unnumbered.
Follows from: only in part, from `RNotes.PartI.Chapter15.Entry_15_8_1.v_hasDerivAt`. Entry_15_8_1.lean proves `v_hasDerivAt : HasDerivAt vNat (vNat x * D x / x) x` (public), the private `square_derivative : (deriv vNat x)^2 = J x^2 * P (vNat x)` with J = f(t)f(t^2)f(t^7)f(t^14) and P = 1-14t+19t^2-14t^3+t^4, and public `deriv_pos_on_branch` (0 < deriv vNat x for x < qStar). These give the node's HasDerivAt with a sqrt, but not in one theorem. Confidence medium-high.
Difference: The public HasDerivAt has the derivative in Lambert-series form `vNat x * D x / x`, not `J * sqrt (P v)`; the sqrt form needs the private `square_derivative` plus the sign from `deriv_pos_on_branch` and P(v) > 0 (private `P_pos`).
Difference: Domain: node 0 < q < exp(-2π/√14); rnote `deriv_pos_on_branch` and `P_pos` use 0 < x < qStar, the same range; `v_hasDerivAt` holds on 0 < x < 1.
Difference: rnote `vNat`/`v14` (q * rpow (...) 4) versus platform `ch15V14`; f versus ch15F as usual.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 14)) :
    HasDerivAt ch15V14 (ch15F q * ch15F (q ^ 2) * ch15F (q ^ 7) * ch15F (q ^ 14) * Real.sqrt (1 - 14 * ch15V14 q + 19 * ch15V14 q ^ 2 - 14 * ch15V14 q ^ 3 + ch15V14 q ^ 4)) q := by
  have hf : ch15F = RNotes.PartI.Chapter15.f := by
    funext x
    unfold ch15F eulerF qPochInf RNotes.PartI.Chapter15.f
    congr 1
  have hv : ch15V14 = RNotes.PartI.Chapter15.Entry_15_8_1.vNat := by
    funext x
    simp only [ch15V14, RNotes.PartI.Chapter15.Entry_15_8_1.vNat, hf]
  rw [hv, hf]
  simpa only [RNotes.PartI.Chapter15.Entry_15_8_1.J,
    RNotes.PartI.Chapter15.Entry_15_8_1.P] using
    RNotes.PartI.Chapter15.Entry_15_8_1.v_hasDerivAt_radical hq0
      (show q < RNotes.PartI.Chapter15.Entry_15_8_1.qStar from hq1)
