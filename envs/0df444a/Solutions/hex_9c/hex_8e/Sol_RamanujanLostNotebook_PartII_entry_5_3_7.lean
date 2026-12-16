-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:29:45.645348+00:00
-- url     : https://prove2.me/submissions/1ffbe7e7-cc6b-411e-bd31-f0951dda854a

import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_ad.hex_38.Def_RNotes_PartII_Chapter05_Entry_5_3_7
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_7`

Title: Cubic psi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.7, p. 105.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_7.identity`. rnote proves `Chapter05.Entry_5_3_7.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (-q;q^2)_n q^(n^2+2n)/(q^4;q^4)_n; right side psi(q^3)/(q^4;q^4)_inf (`eulerFunction (q^4)`). Domain norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum (immediate combination).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2 + 2 * n))
      (thetaPsi (q ^ 3) / eulerF (q ^ 4)) := by
  have hterm : (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2 + 2 * n))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_7.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_7.sourceTerm
    rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ =>
      qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2 + 2 * n)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_7.sourceTerm_summable q hq
  have hval : (∑' n : ℕ, qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2 + 2 * n))
      = thetaPsi (q ^ 3) / eulerF (q ^ 4) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_7.sourceSeries q = thetaPsi (q ^ 3) / eulerF (q ^ 4)
    rw [RNotes.PartII.Chapter05.Entry_5_3_7.identity q hq]
    rw [thetaPsi_eq_psi]
    rfl
  rw [← hval]
  exact hsum.hasSum
