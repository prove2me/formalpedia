-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_6_minus
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:29:04.757207+00:00
-- url     : https://prove2.me/submissions/bf39b3fb-1d64-40cb-a916-373459616946

import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_ca.hex_cf.Def_RNotes_PartII_Chapter05_Entry_5_3_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_6_minus`

Title: Alternating sign in the paired theta identities.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.6, p. 104.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_6.identity`. The second conjunct (`.2`) of `Entry_5_3_6.identity` is minusSeries q = ramanujanTheta(-q, -(q^2))/(q^4;q^4)_inf with minusTerm = (-1)^n (-q;q^2)_n q^(n^2)/(q^4;q^4)_n, the node's summand and value (rnote's `-q ^ 2` parses as -(q^2)). Summability is `Entry_5_3_6.minusTerm_summable`.
Difference: rnote proves the plus and minus cases as one conjunction; the node splits them into two nodes (take `.2`).
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2))
      (ramanujanTheta (-q) (-(q ^ 2)) / eulerF (q ^ 4)) := by
  have hterm : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_6.minusTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_6.minusTerm
    rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_6.minusTerm_summable q hq
  have hval : (∑' n : ℕ,
      (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2))
      = ramanujanTheta (-q) (-(q ^ 2)) / eulerF (q ^ 4) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_6.minusSeries q =
      ramanujanTheta (-q) (-(q ^ 2)) / eulerF (q ^ 4)
    rw [(RNotes.PartII.Chapter05.Entry_5_3_6.identity q hq).2]
    rfl
  rw [← hval]
  exact hsum.hasSum
