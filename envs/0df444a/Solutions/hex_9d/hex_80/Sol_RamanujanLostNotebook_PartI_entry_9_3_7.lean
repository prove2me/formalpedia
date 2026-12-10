-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:51:39.342067+00:00
-- url     : https://prove2.me/submissions/6956c451-a76f-4737-a831-41adaa92ec58

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_5f.Def_RNotes_P2M_PartI_entry_9_3_7_aux
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_7`

Title: Base-squared tripled triangular transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.7, p. 231.
Follows from: the `h = 2` Heine transformation
(`RNotes.PartII.Chapter01.Heine.transformation_crossMultiplied`) at
`(a,b,c,q,t) = (q,-q,0,q,q^2)`, the finite product identity
`(q;q^2)_n (-q;q)_{2n} = (q^(2n+2);q^2)_n`, Euler's product identity
`(q;q^2)_∞ (-q;q)_∞ = 1`, and Entry 9.3.5 at `(q^2, -1)`
(proved in `entry_9_3_5_aux`).
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (qPoch (-q) q n)) * (q ^ n)) / (qPoch q (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((-1 : ℂ) ^ n) * (q ^ ((3 * n) * (n + 1))))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (qPoch (-q) q n)) * (q ^ n)) / (qPoch q (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((-1 : ℂ) ^ n) * (q ^ ((3 * n) * (n + 1))))) := by
  change Summable (e937L q) ∧ Summable (e937R q) ∧
    (∑' n : ℕ, e937L q n) = (∑' n : ℕ, e937R q n)
  by_cases hq0 : q = 0
  · subst q
    have hL0 : (fun n : ℕ => e937L 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e937L, qPoch]
      · have hz : 3*n*(n+1) ≠ 0 := by
          have h : 0 < 3*n*(n+1) := by nlinarith [Nat.pos_of_ne_zero hn]
          exact h.ne'
        rw [if_neg hn]
        simp [e937L, qPoch, zero_pow hz, hn]
    have hR0 : (fun n : ℕ => e937R 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e937R]
      · have hz : 3*n*(n+1) ≠ 0 := by
          have h : 0 < 3*n*(n+1) := by nlinarith [Nat.pos_of_ne_zero hn]
          exact h.ne'
        rw [if_neg hn]
        simp [e937R, zero_pow hz]
    have hs : Summable (fun n : ℕ => if n = 0 then (1:ℂ) else 0) := by
      have hshift : Summable (fun n : ℕ => (if n + 1 = 0 then (1:ℂ) else 0)) := by
        simp
      exact (summable_nat_add_iff 1).mp hshift
    refine ⟨?_, ?_, ?_⟩
    · change Summable (fun n : ℕ => e937L 0 n); rw [hL0]; exact hs
    · change Summable (fun n : ℕ => e937R 0 n); rw [hR0]; exact hs
    · change (∑' n, e937L 0 n) = (∑' n, e937R 0 n); rw [hL0, hR0]
  · have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hb : ‖-q‖ < 1 := by simpa using hq
    have h1q : (1-q) ≠ 0 := by
      intro h
      have he : q = 1 := by linear_combination -h
      rw [he] at hq
      norm_num at hq
    have hc : Heine.DenominatorAdmissible 0 q := by
      intro n
      simp [Entry_1_3_2.finiteQPoch_zero_parameter]
    have hat : Heine.DenominatorAdmissible (q * q^2) (q^2) := by
      intro n
      have hq3 : ‖q * q^2‖ < 1 := by
        rw [show q * q^2 = q^3 by ring, norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q * q^2) (q^2) hq3 hq2 n
    -- Summability of the left series, from the Heine right series.
    have hL : Summable (e937L q) := by
      have hrightS : Summable (fun n => Heine.rightTerm q (-q) 0 q (q^2) n) :=
        Heine.rightSeries_summable q (-q) 0 q (q^2) hq hb hq2 hat
      have h : Summable (fun n : ℕ => (1-q) * e937L q n) :=
        hrightS.congr (fun n => e937_rightTerm q hq hq0 n)
      exact (summable_mul_left_iff h1q).mp h
    -- Summability of the right series, from Entry 9.3.5 at `(q^2, -1)`.
    have hR : Summable (e937R q) := by
      refine (e935_RHS_summable (q^2) (-1) hq2).congr ?_
      intro n
      rw [e937_exp2, e937R]
    refine ⟨hL, hR, ?_⟩
    -- The `h = 2` Heine transformation at `(q, -q, 0, q, q^2)`.
    have hH := Heine.transformation_crossMultiplied q (-q) 0 q (q^2) hq hb (by simpa using hq0) hq2 hc hat
    have hleft : Heine.leftSeries q (-q) 0 q (q^2) = ∑' n, e937L2 q n := by
      unfold Heine.leftSeries
      exact tsum_congr (e937_leftTerm q hq)
    have hright : Heine.rightSeries q (-q) 0 q (q^2) = (1-q) * (∑' n, e937L q n) := by
      unfold Heine.rightSeries
      rw [← tsum_mul_left]
      exact tsum_congr (e937_rightTerm q hq hq0)
    have hz0 : RNotes.qPochhammerInfinity 0 q = 1 := by
      simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    rw [hleft, hright, hz0, one_mul] at hH
    rw [show q * q^2 = q^3 by ring] at hH
    -- Entry 9.3.5 at `(q^2, -1)`.
    have h5 := entry_9_3_5 (q^2) (-1) hq2
    obtain ⟨-, -, -, h5e⟩ := h5
    have hL2 : (∑' n, e937L2 q n) =
        ∑' n, (qPoch ((-(-1)) * (q^2)^(n+1)) (q^2) n * (q^2)^n) / qPoch (q^2) (q^2) n := by
      apply tsum_congr
      intro n
      unfold e937L2
      rw [show (-(-1:ℂ)) * (q^2)^(n+1) = q^(2*n+2) by
            rw [neg_neg, one_mul, pow_succ, ← pow_mul, ← pow_add]]
      rw [show (q^2)^n = q^(2*n) by rw [pow_mul]]
    have hR2 : (∑' n, e937R q n) = ∑' n, (-1:ℂ)^n * (q^2)^(3*n*(n+1)/2) := by
      apply tsum_congr
      intro n
      rw [e937R, e937_exp2]
    have hinf : qPochInf (q^2) (q^2) = RNotes.qPochhammerInfinity (q^2) (q^2) := e935_inf_eq _ _
    have hinfne : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 :=
      RNotes.eulerPochhammerInfinity_ne_zero (q^2) hq2
    have hLHS5 : RNotes.qPochhammerInfinity (q^2) (q^2) * (∑' n, e937L2 q n) = ∑' n, e937R q n := by
      rw [← hL2, ← hR2, hinf] at h5e
      rw [h5e]
      field_simp [hinfne]
    rw [hLHS5] at hH
    -- Euler's product identity and the shift relation.
    have hEuler := Entry_1_7_14.oddProduct_mul_negProduct q hq
    have hcoef : (1-q) * RNotes.qPochhammerInfinity (-q) q *
        RNotes.qPochhammerInfinity (q^3) (q^2) = 1 := by
      rw [show (1-q) * RNotes.qPochhammerInfinity (-q) q *
          RNotes.qPochhammerInfinity (q^3) (q^2)
          = RNotes.qPochhammerInfinity (-q) q *
            ((1-q) * RNotes.qPochhammerInfinity (q^3) (q^2)) by ring]
      rw [e937_shift q hq]
      rw [mul_comm]
      exact hEuler
    have hRHS : RNotes.qPochhammerInfinity (-q) q *
        RNotes.qPochhammerInfinity (q^3) (q^2) * ((1-q) * ∑' n, e937L q n) =
        ∑' n, e937L q n := by
      rw [show RNotes.qPochhammerInfinity (-q) q *
          RNotes.qPochhammerInfinity (q^3) (q^2) * ((1-q) * ∑' n, e937L q n)
          = ((1-q) * RNotes.qPochhammerInfinity (-q) q *
              RNotes.qPochhammerInfinity (q^3) (q^2)) * ∑' n, e937L q n by ring]
      rw [hcoef]
      ring
    rw [hRHS] at hH
    exact hH.symm

