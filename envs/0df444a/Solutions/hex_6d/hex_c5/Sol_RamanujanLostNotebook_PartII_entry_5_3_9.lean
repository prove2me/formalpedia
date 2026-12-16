-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:30:44.353766+00:00
-- url     : https://prove2.me/submissions/d7abb81b-dd5e-472f-8799-8a12bb3a02b6

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_90.hex_1f.Def_RNotes_PartII_Chapter05_Entry_5_3_9
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_9`

Title: Unsigned cubic product with a squared odd Euler denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.9, p. 106.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_9.identity`. rnote proves `Chapter05.Entry_5_3_9.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (q^3;q^6)_n q^(n^2)/((q;q^2)_n^2 (q^4;q^4)_n); right side psi(q^2)/psi(-q) times (q^6;q^12)_inf. Domain norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n ^ 2 * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      (thetaPsi (q ^ 2) / thetaPsi (-q) * qPochInf (q ^ 6) (q ^ 12)) := by
  have hterm : (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n ^ 2 * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_9.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_9.sourceTerm
    simp only [qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n ^ 2 * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_9.sourceTerm_summable q hq
  have hval : (∑' n : ℕ, qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n ^ 2 * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      = thetaPsi (q ^ 2) / thetaPsi (-q) * qPochInf (q ^ 6) (q ^ 12) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_9.sourceSeries q =
      thetaPsi (q ^ 2) / thetaPsi (-q) * qPochInf (q ^ 6) (q ^ 12)
    rw [RNotes.PartII.Chapter05.Entry_5_3_9.identity q hq]
    rw [thetaPsi_eq_psi]
    rfl
  rw [← hval]
  exact hsum.hasSum
