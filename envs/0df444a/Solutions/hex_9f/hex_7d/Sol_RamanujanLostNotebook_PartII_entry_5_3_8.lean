-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:30:16.621239+00:00
-- url     : https://prove2.me/submissions/028474f0-422f-4d2d-8773-156445a0b78b

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_b7.hex_58.Def_RNotes_PartII_Chapter05_Entry_5_3_8
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_8`

Title: Signed cubic product and a psi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.8, p. 105.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_8.identity`. rnote proves `Chapter05.Entry_5_3_8.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (-q^3;q^6)_n q^(n^2)/(q^2;q^2)_(2n); right side psi(-q^2)/psi(-q) times (-q^6;q^12)_inf. In rnote `-q ^ 3` parses as -(q^3), the node's `-(q ^
3)`. Domain norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (-(q ^ 3)) (q ^ 6) n / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (n ^ 2))
      (thetaPsi (-(q ^ 2)) / thetaPsi (-q) * qPochInf (-(q ^ 6)) (q ^ 12)) := by
  have hterm : (fun n : ℕ => qPoch (-(q ^ 3)) (q ^ 6) n / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_8.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_8.sourceTerm
    rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ =>
      qPoch (-(q ^ 3)) (q ^ 6) n / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_8.sourceTerm_summable q hq
  have hval : (∑' n : ℕ,
      qPoch (-(q ^ 3)) (q ^ 6) n / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (n ^ 2))
      = thetaPsi (-(q ^ 2)) / thetaPsi (-q) * qPochInf (-(q ^ 6)) (q ^ 12) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_8.sourceSeries q =
      thetaPsi (-(q ^ 2)) / thetaPsi (-q) * qPochInf (-(q ^ 6)) (q ^ 12)
    rw [RNotes.PartII.Chapter05.Entry_5_3_8.identity q hq]
    rw [thetaPsi_eq_psi]
    rfl
  rw [← hval]
  exact hsum.hasSum
