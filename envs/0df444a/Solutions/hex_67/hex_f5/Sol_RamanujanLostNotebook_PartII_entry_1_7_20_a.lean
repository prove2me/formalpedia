-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_20_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:31:00.553687+00:00
-- url     : https://prove2.me/submissions/34b4f2f8-4f89-4e61-bc21-8027fc760e9c

import Definitions.hex_b8.hex_d4.Def_RamanujanLostNotebook_PartII_ch01_ch01Phi1720
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_51.hex_4f.Def_RNotes_PartII_Chapter01_Entry_1_7_20
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_20_a`

Title: Quadratic-series recurrence.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.20, p. 42, eq. (1.7.24).
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_20.firstAssertion`. `Entry_1_7_20.firstAssertion` under `CorrectedDomain m n a q` (‖q‖<1 and (m≠0 or ‖a*q^n‖<1), the node's hm) states phi a = phi (a*q) + a*q^(m+n) phi (a*q^(2m)); summability for all three arguments via `phiTerm_summable` and `phiConvergent_mul_q_pow`.
Difference: rnote's `phi m n a q` is the tsum of the same summand as the platform's `ch01Phi1720 m n q a` (argument order a, q swapped; exponent m*j^2+n*j).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (m n : ℕ) (a q : ℂ) (hq : ‖q‖ < 1) (hm : m = 0 → ‖a * q ^ n‖ < 1) :
    Summable (fun j : ℕ => a ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) ∧
    Summable (fun j : ℕ => (a * q) ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) ∧
    Summable (fun j : ℕ => (a * q ^ (2 * m)) ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) ∧
    ch01Phi1720 m n q a =
      ch01Phi1720 m n q (a * q) + a * q ^ (m + n) * ch01Phi1720 m n q (a * q ^ (2 * m)) := by
  have hterm (b : ℂ) :
      (fun j : ℕ => b ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j)
        = fun j : ℕ => RNotes.PartII.Chapter01.Entry_1_7_20.phiTerm m n b q j := by
    funext j
    unfold RNotes.PartII.Chapter01.Entry_1_7_20.phiTerm
    simp only [qPoch_eq_finiteQPoch, RNotes.PartII.Chapter01.Entry_1_7_20.phiExponent]
  have hconv : RNotes.PartII.Chapter01.Entry_1_7_20.PhiConvergent m n a q := by
    by_cases hm0 : m = 0
    · exact Or.inr (hm hm0)
    · exact Or.inl hm0
  have hsum (b : ℂ) (hb : RNotes.PartII.Chapter01.Entry_1_7_20.PhiConvergent m n b q) :
      Summable (fun j : ℕ => b ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) := by
    rw [hterm b]
    exact RNotes.PartII.Chapter01.Entry_1_7_20.phiTerm_summable m n b q ⟨hq, hb⟩
  have hb1 : RNotes.PartII.Chapter01.Entry_1_7_20.PhiConvergent m n (a * q) q := by
    simpa [pow_one] using
      RNotes.PartII.Chapter01.Entry_1_7_20.phiConvergent_mul_q_pow m n 1 a q hq hconv
  have hb2 : RNotes.PartII.Chapter01.Entry_1_7_20.PhiConvergent m n (a * q ^ (2 * m)) q :=
    RNotes.PartII.Chapter01.Entry_1_7_20.phiConvergent_mul_q_pow m n (2 * m) a q hq hconv
  have hval : ch01Phi1720 m n q a =
      ch01Phi1720 m n q (a * q) + a * q ^ (m + n) *
        ch01Phi1720 m n q (a * q ^ (2 * m)) := by
    unfold ch01Phi1720
    rw [hterm a, hterm (a * q), hterm (a * q ^ (2 * m))]
    change RNotes.PartII.Chapter01.Entry_1_7_20.phi m n a q =
      RNotes.PartII.Chapter01.Entry_1_7_20.phi m n (a * q) q +
        a * q ^ (m + n) *
          RNotes.PartII.Chapter01.Entry_1_7_20.phi m n (a * q ^ (2 * m)) q
    rw [RNotes.PartII.Chapter01.Entry_1_7_20.firstAssertion m n a q ⟨hq, hconv⟩]
  exact ⟨hsum a hconv, hsum (a * q) hb1, hsum (a * q ^ (2 * m)) hb2, hval⟩
