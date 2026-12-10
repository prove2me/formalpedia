-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T02:04:17.963494+00:00
-- url     : https://prove2.me/submissions/5e3baefd-d267-4ba2-b5df-91d32866edb2

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_42.hex_1b.Def_RNotes_P2M_PartI_entry_9_4_9_aux
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_9`

Title: Alternating pentagonal companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.9, p. 236, eq. (9.4.18).
Follows from: the `h = 2` Heine transformation
(`RNotes.PartII.Chapter01.Heine.transformation_crossMultiplied`) at
`(a,b,c,q,t) = (0,q,-q,q,q)`, Euler's product identity
`(q;q²)_∞ (-q;q)_∞ = 1`, and Entry 9.3.5 at `a = -q` and `a = -q⁻¹`
(proved in `entry_9_3_5`), together with the finite product identity
`(-1;q)_{n+1} (q;q²)_{n+1} = 2 (q^{n+1};q)_{n+1}`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q (2 * n)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (q ^ ((2 * n) + 1))))) ∧
    (∑' n : ℕ, (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q (2 * n)))) = (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (q ^ ((2 * n) + 1))))) := by
  change Summable (e949L q) ∧ Summable (e949R q) ∧
    (∑' n : ℕ, e949L q n) = (∑' n : ℕ, e949R q n)
  by_cases hq0 : q = 0
  · subst q
    have hL0 : (fun n : ℕ => e949L 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e949L, qPoch]
      · rw [if_neg hn]
        simp [e949L, qPoch, zero_pow hn]
    have hR0 : (fun n : ℕ => e949R 0 n) = fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e949R]
      · have hz : n*(3*n+1)/2 ≠ 0 := by
          have h : 0 < n*(3*n+1)/2 :=
            Nat.div_pos (by nlinarith [Nat.pos_of_ne_zero hn]) (by norm_num)
          exact h.ne'
        have hz2 : 2*n+1 ≠ 0 := by omega
        rw [if_neg hn]
        simp [e949R, zero_pow hz, zero_pow hz2]
    have hs : Summable (fun n : ℕ => if n = 0 then (1:ℂ) else 0) := by
      have hshift : Summable (fun n : ℕ => (if n + 1 = 0 then (1:ℂ) else 0)) := by
        simp
      exact (summable_nat_add_iff 1).mp hshift
    refine ⟨?_, ?_, ?_⟩
    · change Summable (fun n : ℕ => e949L 0 n); rw [hL0]; exact hs
    · change Summable (fun n : ℕ => e949R 0 n); rw [hR0]; exact hs
    · change (∑' n, e949L 0 n) = (∑' n, e949R 0 n); rw [hL0, hR0]
  · have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hc : Heine.DenominatorAdmissible (-q) q := by
      intro n
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq n
    have hat : Heine.DenominatorAdmissible (0*q) (q^2) := by
      intro n
      simp [Entry_1_3_2.finiteQPoch_zero_parameter]
    -- Summability of the left series, from the Heine left series.
    have hL : Summable (e949L q) := by
      refine (Heine.leftSeries_summable 0 q (-q) q q hq hq hq0 hq hc).congr ?_
      intro n
      exact e949_leftTerm q hq n
    -- Summability of the Heine right series.
    have hD : Summable (e949D q) := by
      refine (Heine.rightSeries_summable 0 q (-q) q q hq hq hq hat).congr ?_
      intro n
      exact e949_rightTerm q hq hq0 n
    -- Summability of the two Entry 9.3.5 left series.
    have hA : Summable (e949A q) := by
      refine (entry_9_3_5 q (-(q⁻¹)) hq).1.congr ?_
      intro n
      unfold e949A
      rw [e949_A_arg q hq0 n]
    have hB0 : Summable (fun n : ℕ => qPoch (q^(n+2)) q n * q^n / qPoch q q n) := by
      refine (entry_9_3_5 q (-q) hq).1.congr ?_
      intro n
      rw [show (-(-q)) = q by ring,
          show q * q^(n+1) = q^(n+2) by exact (pow_succ' q (n+1)).symm]
    have hB : Summable (e949B q) := by
      refine (hB0.mul_left q).congr ?_
      intro n
      unfold e949B
      ring
    -- Summability of the two Entry 9.3.5 right series.
    have hAR : Summable (fun n : ℕ => (-1:ℂ)^n * q^(n*(3*n+1)/2)) := by
      refine (entry_9_3_5 q (-(q⁻¹)) hq).2.1.congr ?_
      intro n
      exact e949_A_rhs q hq0 n
    have hBR : Summable (fun n : ℕ => (-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n)) := by
      refine (entry_9_3_5 q (-q) hq).2.1.congr ?_
      intro n
      exact e949_B_rhs q n
    -- Summability of the right series of Entry 9.4.9.
    have hR : Summable (e949R q) := by
      refine (hAR.add (hBR.mul_left q)).congr ?_
      intro n
      exact (e949_R_split q n).symm
    refine ⟨hL, hR, ?_⟩
    -- The `h = 2` Heine transformation at `(0,q,-q,q,q)`.
    have hH := Heine.transformation_crossMultiplied 0 q (-q) q q hq hq hq0 hq hc hat
    have hleft : Heine.leftSeries 0 q (-q) q q = ∑' n, e949L q n := by
      unfold Heine.leftSeries
      exact tsum_congr (e949_leftTerm q hq)
    have hright : Heine.rightSeries 0 q (-q) q q = ∑' n, e949D q n := by
      unfold Heine.rightSeries
      exact tsum_congr (e949_rightTerm q hq hq0)
    have hz0 : RNotes.qPochhammerInfinity (0*q) (q^2) = 1 := by
      simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    rw [hleft, hright, hz0, mul_one] at hH
    -- Euler's product identity kills the left coefficient.
    have hEuler := Entry_1_7_14.oddProduct_mul_negProduct q hq
    have hcoef : RNotes.qPochhammerInfinity (-q) q *
        RNotes.qPochhammerInfinity q (q^2) = 1 := by
      rw [mul_comm]
      exact hEuler
    rw [hcoef, one_mul] at hH
    -- The two Entry 9.3.5 right series.
    have h5A := entry_9_3_5 q (-(q⁻¹)) hq
    obtain ⟨-, -, -, h5Ae⟩ := h5A
    have hAeq : (∑' n, e949A q n) =
        (∑' n, (-1:ℂ)^n * q^(n*(3*n+1)/2)) / qPochInf q q := by
      have hL' : (∑' n, e949A q n) =
          ∑' n, (qPoch ((-(-(q⁻¹))) * q^(n+1)) q n * q^n / qPoch q q n) := by
        apply tsum_congr
        intro n
        unfold e949A
        rw [e949_A_arg q hq0 n]
      have hR' : (∑' n, (-(q⁻¹))^n * q^(3*n*(n+1)/2)) =
          ∑' n, (-1:ℂ)^n * q^(n*(3*n+1)/2) := by
        apply tsum_congr
        intro n
        exact e949_A_rhs q hq0 n
      rw [hL', h5Ae, hR']
    have h5B := entry_9_3_5 q (-q) hq
    obtain ⟨-, -, -, h5Be⟩ := h5B
    have hB0eq : (∑' n, qPoch (q^(n+2)) q n * q^n / qPoch q q n) =
        (∑' n, (-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n)) / qPochInf q q := by
      have hL' : (∑' n, qPoch (q^(n+2)) q n * q^n / qPoch q q n) =
          ∑' n, (qPoch ((-(-q)) * q^(n+1)) q n * q^n / qPoch q q n) := by
        apply tsum_congr
        intro n
        rw [e949_B_arg q hq0 n]
      have hR' : (∑' n, (-q)^n * q^(3*n*(n+1)/2)) =
          ∑' n, (-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n) := by
        apply tsum_congr
        intro n
        exact e949_B_rhs q n
      rw [hL', h5Be, hR']
    have hBsum : (∑' n, e949B q n) =
        q * (∑' n, qPoch (q^(n+2)) q n * q^n / qPoch q q n) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      unfold e949B
      ring
    have hS : (∑' n, e949R q n) =
        (∑' n, (-1:ℂ)^n * q^(n*(3*n+1)/2)) +
        q * (∑' n, (-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n)) := by
      rw [← tsum_mul_left, ← Summable.tsum_add hAR (hBR.mul_left q)]
      apply tsum_congr
      intro n
      exact e949_R_split q n
    have hinfne : RNotes.qPochhammerInfinity q q ≠ 0 :=
      RNotes.eulerPochhammerInfinity_ne_zero q hq
    have hAB : RNotes.qPochhammerInfinity q q *
        ((∑' n, e949A q n) + (∑' n, e949B q n)) = ∑' n, e949R q n := by
      rw [hAeq, hBsum, hB0eq, hS, e935_inf_eq q q]
      field_simp [hinfne]
    -- The termwise identities give `Σ D = Σ A + Σ B`.
    have hDsum : (∑' n, e949D q n) = 1 + 2 * (∑' n, e949B q n) := by
      rw [hD.tsum_eq_zero_add, e949_D_zero, ← tsum_mul_left]
      rw [tsum_congr (fun n => e949_D_succ q hq hq0 n)]
    have hAsum : (∑' n, e949A q n) = 1 + (∑' n, e949B q n) := by
      rw [hA.tsum_eq_zero_add, e949_A_zero]
      rw [tsum_congr (fun n => e949_A_succ q hq n)]
    have hDsplit : (∑' n, e949D q n) = (∑' n, e949A q n) + (∑' n, e949B q n) := by
      rw [hDsum, hAsum]
      ring
    rw [hH, hDsplit, hAB]

