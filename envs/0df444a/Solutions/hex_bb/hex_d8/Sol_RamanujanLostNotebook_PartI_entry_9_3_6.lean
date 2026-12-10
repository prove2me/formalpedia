-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:51:36.923816+00:00
-- url     : https://prove2.me/submissions/7de22751-5720-46f8-b280-d0ce41977d0e

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_96.hex_4a.Def_RNotes_P2M_PartI_entry_9_3_6_aux
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_6`

Title: Tripled triangular false theta transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.6, p. 231, eq. (9.3.12).
Follows from: the `h = 2` Heine transformation
(`RNotes.PartII.Chapter01.Heine.transformation_crossMultiplied`) at
`(a,b,c,q,t) = (0,q,-q^2,q,q)`, the finite product identity
`(-q;q)_m (q;q^2)_m = (q^(m+1);q)_m`, Euler's product identity
`(q;q^2)_∞ (-q;q)_∞ = 1`, and Entry 9.3.5 at `a = -1`
(proved in `entry_9_3_5_aux`).
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q ((2 * n) + 1)))) ∧
    Summable (fun n : ℕ => (((-1 : ℂ) ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) ∧
    (∑' n : ℕ, (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q ((2 * n) + 1)))) = (∑' n : ℕ, (((-1 : ℂ) ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) := by
  change Summable (e936L q) ∧ Summable (e936R q) ∧
    (∑' n : ℕ, e936L q n) = (∑' n : ℕ, e936R q n)
  by_cases hq0 : q = 0
  · subst q
    have hL0 : (fun n : ℕ => e936L 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e936L, qPoch]
      · rw [if_neg hn]
        simp [e936L, qPoch, zero_pow hn]
    have hR0 : (fun n : ℕ => e936R 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e936R]
      · have hz : (3*n*(n+1))/2 ≠ 0 := by
          have h : 0 < (3*n*(n+1))/2 :=
            Nat.div_pos (by nlinarith [Nat.pos_of_ne_zero hn]) (by norm_num)
          exact h.ne'
        rw [if_neg hn]
        simp [e936R, zero_pow hz]
    have hs : Summable (fun n : ℕ => if n = 0 then (1:ℂ) else 0) := by
      have hshift : Summable (fun n : ℕ => (if n + 1 = 0 then (1:ℂ) else 0)) := by
        simp
      exact (summable_nat_add_iff 1).mp hshift
    refine ⟨?_, ?_, ?_⟩
    · change Summable (fun n : ℕ => e936L 0 n); rw [hL0]; exact hs
    · change Summable (fun n : ℕ => e936R 0 n); rw [hR0]; exact hs
    · change (∑' n, e936L 0 n) = (∑' n, e936R 0 n); rw [hL0, hR0]
  · have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have h1q : (1+q) ≠ 0 := by
      intro h
      have he : q = -1 := by linear_combination h
      rw [he] at hq
      norm_num at hq
    have hc : Heine.DenominatorAdmissible (-(q^2)) q := by
      intro n
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(q^2)) q (by simpa using hq2) hq n
    have hat : Heine.DenominatorAdmissible (0*q) (q^2) := by
      intro n
      simp [Entry_1_3_2.finiteQPoch_zero_parameter]
    -- Summability of the left series, from the Heine left series.
    have hL : Summable (e936L q) := by
      have hleftS : Summable (fun n => Heine.leftTerm 0 q (-(q^2)) q q n) :=
        Heine.leftSeries_summable 0 q (-(q^2)) q q hq hq hq0 hq hc
      have h : Summable (fun n : ℕ => (1+q) * e936L q n) :=
        hleftS.congr (fun n => e936_leftTerm q hq n)
      exact (summable_mul_left_iff h1q).mp h
    -- Summability of the right series, from Entry 9.3.5 at `a = -1`.
    have hR : Summable (e936R q) := by
      refine (e935_RHS_summable q (-1) hq).congr ?_
      intro n
      rfl
    refine ⟨hL, hR, ?_⟩
    -- The `h = 2` Heine transformation at `(0, q, -q^2, q, q)`.
    have hH := Heine.transformation_crossMultiplied 0 q (-(q^2)) q q hq hq hq0 hq hc hat
    have hleft : Heine.leftSeries 0 q (-(q^2)) q q = (1+q) * (∑' n, e936L q n) := by
      unfold Heine.leftSeries
      rw [← tsum_mul_left]
      exact tsum_congr (e936_leftTerm q hq)
    have hright : Heine.rightSeries 0 q (-(q^2)) q q = ∑' m, e936L5 q m := by
      unfold Heine.rightSeries
      exact tsum_congr (e936_rightTerm q hq hq0)
    have hz0 : RNotes.qPochhammerInfinity (0*q) (q^2) = 1 := by
      simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    rw [hleft, hright, hz0, mul_one] at hH
    -- The left-hand side collapses to `∑' n, e936L q n`.
    have hLHS : RNotes.qPochhammerInfinity (-(q^2)) q *
        RNotes.qPochhammerInfinity q (q^2) * ((1+q) * ∑' n, e936L q n) =
        ∑' n, e936L q n := by
      rw [show RNotes.qPochhammerInfinity (-(q^2)) q *
          RNotes.qPochhammerInfinity q (q^2) * ((1+q) * ∑' n, e936L q n)
          = ((1+q) * RNotes.qPochhammerInfinity (-(q^2)) q) *
            RNotes.qPochhammerInfinity q (q^2) * ∑' n, e936L q n by ring]
      rw [e936_shift q hq]
      rw [show RNotes.qPochhammerInfinity (-q) q *
          RNotes.qPochhammerInfinity q (q^2) = 1 by
            rw [mul_comm]
            exact Entry_1_7_14.oddProduct_mul_negProduct q hq]
      ring
    rw [hLHS] at hH
    -- Entry 9.3.5 at `a = -1`.
    have h5 := entry_9_3_5 q (-1) hq
    obtain ⟨-, -, -, h5e⟩ := h5
    have h5e' : (∑' m, e936L5 q m) = (∑' m, e936R q m) / qPochInf q q := by
      simpa [e936L5, e936R] using h5e
    rw [h5e'] at hH
    -- Cancel `qPochInf q q`.
    have hinf : qPochInf q q = RNotes.qPochhammerInfinity q q := e935_inf_eq q q
    have hinfne : RNotes.qPochhammerInfinity q q ≠ 0 :=
      RNotes.eulerPochhammerInfinity_ne_zero q hq
    rw [hinf] at hH
    have hcancel : RNotes.qPochhammerInfinity q q *
        ((∑' n, e936R q n) / RNotes.qPochhammerInfinity q q) =
        ∑' n, e936R q n := by
      field_simp [hinfne]
    rw [hcancel] at hH
    exact hH

