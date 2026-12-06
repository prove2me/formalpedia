-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:28:53.880483+00:00
-- url     : https://prove2.me/submissions/cbf7ad6a-fd59-4baf-b080-19960416b784

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_c0.hex_bd.Def_RNotes_PartI_Chapter12_Entry_12_3_6
import Definitions.hex_68.hex_8d.Def_RNotes_PartII_Chapter07_Entry_7_2_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_6`

Title: Cubic mock theta identity at unit parameter.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.6, p. 269, eq. (12.3.12).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_6.entry_12_3_6 (q) (hq : ‖q‖ < 1)`, display (12.3.12), whose left denominator is `poch (-(q ^ 3)) (q ^ 3) n ^ 2` as in the node. Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves. (Its def also has the index `2 * n` instead of the square.)
Difference: the node's nonvanishing hypotheses `hd*` are extra (not needed by the rnote theorem).
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
Difference: rnote `ramPhi`/`ramPsi` (namespace `RNotes.PartI.Chapter12.PF`) have the same formulas as platform `thetaPhi`/`thetaPsi` (name only).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1236_poch (x Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x Q n = qPoch x Q n :=
  RNotes.finiteQPoch_eq_prod_range x Q n

private theorem entry1236_pinf (x Q : ℂ) :
    RNotes.qPochhammerInfinity x Q = qPochInf x Q := rfl

private theorem entry1236_phi (q : ℂ) :
    RNotes.PartI.Chapter12.PF.ramPhi q = thetaPhi q := rfl

private theorem entry1236_prefix_ne_zero {x Q : ℂ}
    (h : ∀ n : ℕ, qPoch x Q (n + 1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [RNotes.Upstream.finiteQPoch_zero]
  | succ n => simpa only [entry1236_poch, Nat.succ_eq_add_one] using h n

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch ((-(q ^ 3))) ((q ^ 3)) (n)) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((-q)) ((q ^ 3)) ((n + 1))) * (qPoch ((-(q ^ 2))) ((q ^ 3)) ((n + 1)))) ≠ 0)
    (hd2 : (qPochInf ((q ^ 3)) ((q ^ 3))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (3 * (n ^ 2))) / ((qPoch ((-(q ^ 3))) ((q ^ 3)) (n)) ^ 2))
    let s1 : ℕ → ℂ := fun n => ((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch ((-q)) ((q ^ 3)) ((n + 1))) * (qPoch ((-(q ^ 2))) ((q ^ 3)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = ((4 * (∑' n : ℕ, s1 n)) + (((thetaPhi ((-q))) ^ 2) / (qPochInf ((q ^ 3)) ((q ^ 3))))) := by
  intro s0 s1
  have hQ : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h0 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(q ^ 3)) (q ^ 3) n ≠ 0 := by
    intro n
    simpa only [entry1236_poch] using hd0 n
  have h1 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-q) (q ^ 3) n ≠ 0 :=
    entry1236_prefix_ne_zero (fun n h => hd1 n (by rw [h, zero_mul]))
  have h2 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 3) n ≠ 0 :=
    entry1236_prefix_ne_zero (fun n h => hd1 n (by rw [h, mul_zero]))
  have H0 := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) (-(q ^ 3)) (-(q ^ 3)) (q ^ 3)
    (fun n => n ^ 2) (fun n => n) (fun n => n)
    hQ h0 h0 (fun _ => le_rfl)
  have hs0 : Summable s0 := by
    refine H0.congr ?_
    intro n
    simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
      s0, one_pow, one_mul, entry1236_poch, pow_mul, pow_two]
  have H1 := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) (-q) (-(q ^ 2)) (q ^ 3)
    (fun n => n ^ 2 + n) (fun n => n + 1) (fun n => n + 1)
    hQ h1 h2 (by intro n; omega)
  have hs1 : Summable s1 := by
    refine (H1.mul_left q).congr ?_
    intro n
    change q * RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel
      1 (-q) (-(q ^ 2)) (q ^ 3)
      (fun m => m ^ 2 + m) (fun m => m + 1) (fun m => m + 1) n = s1 n
    simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
      s1, one_pow, one_mul, entry1236_poch]
    have hp : q ^ (3 * n ^ 2 + 3 * n + 1) = q * (q ^ 3) ^ (n ^ 2 + n) := by
      rw [← pow_mul q 3 (n ^ 2 + n), Nat.mul_add, pow_succ']
    rw [hp, mul_div_assoc]
  refine ⟨hs0, hs1, ?_⟩
  have H := RNotes.PartI.Chapter12.Entry_12_3_6.entry_12_3_6 q hq
  simpa only [s0, s1, RNotes.PartI.Chapter12.PF.poch,
    RNotes.PartI.Chapter12.PF.pinf, entry1236_poch, entry1236_pinf,
    entry1236_phi] using H
