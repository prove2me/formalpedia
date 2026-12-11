-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_14_2_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:47:19.731043+00:00
-- url     : https://prove2.me/submissions/5ffc6919-e4ec-4250-8f59-4d0d5e572633

import Definitions.hex_c3.hex_c6.Def_RNotes_PartI_Chapter14_Entry_14_3_7_d2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3a.hex_55.Def_RNotes_PartI_Chapter14_Entry_14_3_7
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_14_2_7`

Title: Dual cubic eta quotient as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.7, p. 314, eq. (14.2.14).
Follows from: only in part, from `RNotes.PartI.Chapter14.Entry_14_3_7.cubic_lambert`. Same identity as (14.2.14): sum (n+1)^2 t^(n+1)/(1+t^(n+1)+t^(2(n+1))) = t E(t^3)^9/E(t)^3 (`weightTerm`), but the theorem is `private` in Entry_14_3_7 and `weightTerm` is a private def. Confidence high on the mathematics.
Difference: the rnote theorem and `weightTerm` are `private` in Entry_14_3_7; a bridge needs them made public or reproved
Difference: rnote gives a `tsum` equation under `‖t‖ < 1` and `t ≠ 0`; the node asks for `HasSum` (needs summability of the series) with no `q ≠ 0` hypothesis (q = 0 trivial)
Difference: the node adds the conjunct `eulerF q ≠ 0`; rnote writes `qPochhammerInfinity t t` and `qPochhammerInfinity (t^3) (t^3)` for eulerF (name-only)
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 + q ^ (n + 1) + q ^ (2 * (n + 1)))) (q * eulerF (q ^ 3) ^ 9 / eulerF q ^ 3) := by
  have he (z : ℂ) : eulerF z = RNotes.qPochhammerInfinity z z := by
    rfl
  constructor
  · rw [he]
    exact RNotes.PartI.Chapter14.Entry_14_3_7.cubic_euler_ne q hq
  · by_cases h : q = 0
    · subst q
      simp
    · rw [he, he]
      exact RNotes.PartI.Chapter14.Entry_14_3_7.cubic_lambert_hasSum q hq h
