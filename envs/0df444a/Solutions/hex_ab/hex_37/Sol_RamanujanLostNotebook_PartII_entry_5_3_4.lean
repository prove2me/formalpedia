-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:31:41.81427+00:00
-- url     : https://prove2.me/submissions/d079ac9c-9629-4e7f-be7b-9a7115ca833f

import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_7e.hex_ce.Def_RNotes_PartII_Chapter05_Entry_5_3_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_4`

Title: Cubic product correction to a theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.4, p. 103, eq. (5.3.7).
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_4.identity`. rnote proves `Chapter05.Entry_5_3_4.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (q^3;q^6)_n q^(2n^2)/((q;q^2)_n (q^2;q^2)_(2n)); right side ramanujanTheta(-q,-q^5)/(q;q)_inf times (q^9;q^18)_inf. rnote's `eulerFunction q` is
(q;q)_inf, the node's eulerF q. Domain norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) (2 * n)) * q ^ (2 * n ^ 2))
      (ramanujanTheta (-q) (-(q ^ 5)) / eulerF q * qPochInf (q ^ 9) (q ^ 18)) := by
  have hterm : (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) (2 * n)) * q ^ (2 * n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_4.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_4.sourceTerm
    simp only [qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) (2 * n)) * q ^ (2 * n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_4.sourceTerm_summable q hq
  have hval : (∑' n : ℕ, qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) (2 * n)) * q ^ (2 * n ^ 2))
      = ramanujanTheta (-q) (-(q ^ 5)) / eulerF q * qPochInf (q ^ 9) (q ^ 18) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_4.sourceSeries q =
      ramanujanTheta (-q) (-(q ^ 5)) / eulerF q * qPochInf (q ^ 9) (q ^ 18)
    rw [RNotes.PartII.Chapter05.Entry_5_3_4.identity q hq]
    rfl
  rw [← hval]
  exact hsum.hasSum
