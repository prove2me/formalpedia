-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:31:07.619456+00:00
-- url     : https://prove2.me/submissions/9f8c9d02-008d-4c2e-bade-ee01832d33eb

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_40.hex_87.Def_RNotes_PartII_Chapter05_Entry_5_3_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_1`

Title: Parameterized quadratic theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.1, p. 99, eq. (5.3.1).
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_1.identity`. rnote proves `Chapter05.Entry_5_3_1.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. The left summand matches the node term by term (finite q-Pochhammer products (-aq;q^2)_n (-q/a;q^2)_n, denominator (q^2;q^2)_(2n), power q^(2 n^2)); the
right side is ramanujanTheta(a q^3, q^3/a)/(q^2;q^2)_inf. Domain: a <> 0 and norm q < 1, the same as the node. The case q = 0 is handled inside `identity` (`identity_zero`). Summability: `Entry_5_3_1.sourceTerm_summable` needs only norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    HasSum (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      (ramanujanTheta (a * q ^ 3) (q ^ 3 / a) / qPochInf (q ^ 2) (q ^ 2)) := by
  have hterm : (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_1.sourceTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_1.sourceTerm
    simp only [qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_1.sourceTerm_summable a q hq
  have hval : (∑' n : ℕ, qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      = ramanujanTheta (a * q ^ 3) (q ^ 3 / a) / qPochInf (q ^ 2) (q ^ 2) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_1.sourceSeries a q =
      ramanujanTheta (a * q ^ 3) (q ^ 3 / a) / qPochInf (q ^ 2) (q ^ 2)
    rw [RNotes.PartII.Chapter05.Entry_5_3_1.identity a q ⟨ha, hq⟩]
    rfl
  rw [← hval]
  exact hsum.hasSum
