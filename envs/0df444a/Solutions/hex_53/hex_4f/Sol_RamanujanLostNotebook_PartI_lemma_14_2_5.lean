-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_14_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:57.576622+00:00
-- url     : https://prove2.me/submissions/755031ee-66da-48a7-a28e-b17fc3e7593e

import Definitions.hex_18.hex_69.Def_RNotes_PartI_Chapter14_Entry_14_3_5_d2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_03.hex_da.Def_RNotes_PartI_Chapter14_Entry_14_3_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_14_2_5`

Title: Character Lambert expansion of the cubic eta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.5, p. 312, eq. (14.2.10).
Follows from: only in part, from `RNotes.PartI.Chapter14.Entry_14_3_5.character_lambert`. Same identity as (14.2.10) in the form `1 - 9 * M Q = E Q ^ 9 / E (Q ^ 3) ^ 3` with M Q = sum chi3(n+1) (n+1)^2 Q^(n+1)/(1-Q^(n+1)), but the theorem is `private` (cannot be cited from a bridge without removing `private`; `M`, `E`, `Rterm` also private). Confidence medium-high.
Difference: the rnote theorem is `private theorem` in Entry_14_3_5, as are `M`, `E`, `Rterm`
Difference: rnote sums `∑' n, chi3 (n+1) * (n+1)^2 Q^(n+1) / (1 - Q^(n+1))` over all n; the node groups the terms in residue classes mod 3, `(3n+2)^2 q^(3n+2)/(1-q^(3n+2)) - (3n+1)^2 q^(3n+1)/(1-q^(3n+1))`, so a regrouping of the sum (terms with 3 | n+1 vanish) is needed
Difference: rnote gives a `tsum` equation under `‖Q‖ < 1` and `Q ≠ 0`; the node asks for `HasSum` (needs summability), has no `Q ≠ 0` hypothesis (q = 0 is trivial), and adds the conjunct `eulerF (q^3) ≠ 0` (available via the private `poch_ne181`)
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF (q ^ 3) ≠ 0 ∧
    HasSum (fun n : ℕ => ((3 * n + 2 : ℕ) : ℂ) ^ 2 * q ^ (3 * n + 2) / (1 - q ^ (3 * n + 2)) -
      ((3 * n + 1 : ℕ) : ℂ) ^ 2 * q ^ (3 * n + 1) / (1 - q ^ (3 * n + 1))) ((eulerF q ^ 9 / eulerF (q ^ 3) ^ 3 - 1) / 9) := by
  have he (z : ℂ) : eulerF z = RNotes.qPochhammerInfinity z z := by
    rfl
  simp only [he]
  exact RNotes.PartI.Chapter14.Entry_14_3_5.character_lambert_grouped q hq
