-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_6_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:30.425819+00:00
-- url     : https://prove2.me/submissions/6199e76b-a0af-42a9-9bb5-b5c9e3dbf0ed

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_40.hex_74.Def_RNotes_PartII_Chapter01_Entry_1_6_5
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_6_6`

Title: Triangular theta from an alternating quadratic series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.6, p. 27, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_6_6.identity`. `Entry_1_6_6.identity`: sum (-1)^n q^(n^2+n)/((q^2;q^2)_n (1-q^(2n+1))) = psi q with rnote's `psi q = sum q^(triangular n)` on ‖q‖<1; same function as platform `thetaPsi` (definitions agree).
Difference: Node concludes `HasSum f (thetaPsi q)`; rnote proves the tsum equation, and has no standalone summability lemma for this series in the file (summability of the summand would need a short Gaussian-decay bound or comes from Entry_1_6_5 at a=-1).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 1)))) (thetaPsi q) := by
  -- The node summand is rnote's `Entry_1_6_6.leftTerm`, via the qPoch bridge.
  have hterm : (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 1))))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_6.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_6_6.leftTerm
    rw [qPoch_eq_finiteQPoch]
  -- Summability: the `a=-1` double series of Entry 1.6.5 is summable, so its
  -- rows (which are `leftTerm (-1) q`) are summable.
  have hsafe : RNotes.PartII.Chapter01.Entry_1_6_5.safeDomain (-1) q :=
    RNotes.PartII.Chapter01.Entry_1_6_6.entry165SafeDomain q hq
  have hdouble := RNotes.PartII.Chapter01.Entry_1_6_5.doubleTerm_summable (-1) q hsafe
  have hiter := hdouble.hasSum.prod_fiberwise fun m => (hdouble.prod_factor m).hasSum
  have hrows : Summable (fun m : ℕ => RNotes.PartII.Chapter01.Entry_1_6_5.leftTerm (-1) q m) :=
    hiter.summable.congr fun m =>
      RNotes.PartII.Chapter01.Entry_1_6_5.row_eq_leftTerm (-1) q m hsafe
  have hsum : Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 1)))) := by
    rw [hterm]
    exact hrows.congr fun n =>
      (RNotes.PartII.Chapter01.Entry_1_6_6.leftTerm_eq_entry165 q n).symm
  -- The value: rnote's tsum equals `psi q`, and `thetaPsi` is `psi`.
  have hval : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 1)))) = thetaPsi q := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_6_6.leftSeries q = thetaPsi q
    rw [RNotes.PartII.Chapter01.Entry_1_6_6.relationToSource q hq]
    exact (thetaPsi_eq_psi q).symm
  rw [← hval]
  exact hsum.hasSum
