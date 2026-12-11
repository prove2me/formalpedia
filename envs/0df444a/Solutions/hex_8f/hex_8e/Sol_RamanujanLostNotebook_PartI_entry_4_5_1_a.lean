-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T14:55:14.52489+00:00
-- url     : https://prove2.me/submissions/6ab0d214-02d5-400a-ad15-69b69935a67f

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_59.hex_b0.Def_RNotes_P2M_PartI_entry_4_5_1_aux
import Theorems.hex_8a.hex_de.Thm_RamanujanLostNotebook_PartI_entry_4_2_3
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_5_1_a`

Title: Unilateral representation, component 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.5.1, p. 121, eq. (4.5.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

set_option maxHeartbeats 1000000

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
set_option maxHeartbeats 1000000
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧
    (∀ n : ℕ, qPoch (q ^ 2) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (ch04FiniteDenTerm 2 (3) 0 q) ∧
    (∀ n : ℕ, qPoch (q ^ 3) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (ch04FiniteDenTerm 3 (7) 2 q) ∧
    eulerF (q ^ 5) / ch04C q = (∑' n : ℕ, ch04FiniteDenTerm 2 (3) 0 q n) - (∑' n : ℕ, ch04FiniteDenTerm 3 (7) 2 q n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hqPoch : ∀ a : ℂ, qPochInf a 0 = 1 - a := by
      intro a
      rw [qPochInf, tprod_eq_mulSingle (f := fun k : ℕ => (1 - a * 0^k)) 0]
      · simp
      · intro k hk
        simp
        exact Or.inr hk
    have heuler0 : eulerF 0 = 1 := by
      rw [eulerF, hqPoch]
      norm_num
    have hC0 : ch04C 0 = 1 := by
      rw [ch04C]
      simp [hqPoch]
    have hPoch2 : ∀ n : ℕ, qPoch ((0:ℂ) ^ 2) ((0:ℂ) ^ 5) (n + 1) ≠ 0 := by
      intro n
      simp [qPoch]
    have hPoch3 : ∀ n : ℕ, qPoch ((0:ℂ) ^ 3) ((0:ℂ) ^ 5) (n + 1) ≠ 0 := by
      intro n
      simp [qPoch]
    have hterm1 : ∀ n : ℕ, n ≠ 0 → ch04FiniteDenTerm 2 3 0 (0:ℂ) n = 0 := by
      intro n hn
      rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch, ch04AlternatingTerm]
      have hpos : (0:ℤ) < (5*(n:ℤ)^2 + 3*(n:ℤ) + 0)/2 := by
        have hn1 : (1:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hnum : (0:ℤ) < 5*(n:ℤ)^2 + 3*(n:ℤ) + 0 := by nlinarith [sq_nonneg (n:ℤ), hn1]
        have h1 : (1:ℤ) ≤ (5*(n:ℤ)^2 + 3*(n:ℤ) + 0)/2 := by
          rw [Int.le_ediv_iff_mul_le (by norm_num : (0:ℤ) < 2)]
          nlinarith [sq_nonneg (n:ℤ), hn1]
        omega
      have htoNat : ((5*(n:ℤ)^2 + 3*(n:ℤ) + 0)/2).toNat ≠ 0 :=
        fun h => absurd (Int.toNat_eq_zero.mp h) (not_le.mpr hpos)
      rw [zero_pow htoNat, mul_zero, zero_div]
    have hterm2 : ∀ n : ℕ, n ≠ 0 → ch04FiniteDenTerm 3 7 2 (0:ℂ) n = 0 := by
      intro n hn
      rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch, ch04AlternatingTerm]
      have hpos : (0:ℤ) < (5*(n:ℤ)^2 + 7*(n:ℤ) + 2)/2 := by
        have hn1 : (1:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hnum : (0:ℤ) < 5*(n:ℤ)^2 + 7*(n:ℤ) + 2 := by nlinarith [sq_nonneg (n:ℤ), hn1]
        have h1 : (1:ℤ) ≤ (5*(n:ℤ)^2 + 7*(n:ℤ) + 2)/2 := by
          rw [Int.le_ediv_iff_mul_le (by norm_num : (0:ℤ) < 2)]
          nlinarith [sq_nonneg (n:ℤ), hn1]
        omega
      have htoNat : ((5*(n:ℤ)^2 + 7*(n:ℤ) + 2)/2).toNat ≠ 0 :=
        fun h => absurd (Int.toNat_eq_zero.mp h) (not_le.mpr hpos)
      rw [zero_pow htoNat, mul_zero, zero_div]
    have hS1 : Summable (ch04FiniteDenTerm 2 3 0 (0:ℂ)) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; exact hterm1 n (by simpa using hn))
    have hS2 : Summable (ch04FiniteDenTerm 3 7 2 (0:ℂ)) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; exact hterm2 n (by simpa using hn))
    have hsum1 : (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 (0:ℂ) n) = 1 := by
      rw [tsum_eq_single 0]
      · norm_num [ch04FiniteDenTerm, ch04AlternatingTerm, qPoch]
      · exact hterm1
    have hsum2 : (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 (0:ℂ) n) = 0 := by
      rw [tsum_eq_single 0]
      · norm_num [ch04FiniteDenTerm, ch04AlternatingTerm, qPoch]
      · exact hterm2
    refine ⟨?_, hPoch2, hS1, hPoch3, hS2, ?_⟩
    · rw [hC0]; norm_num
    · rw [hsum1, hsum2, show (0:ℂ)^5 = 0 by norm_num, heuler0, hC0]; norm_num
  · obtain ⟨hf, hC, hα, hβ, h423⟩ := entry_4_2_3 q hq
    have hq5 : ‖q^5‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq3 : ‖q^3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hPoch2 : ∀ n : ℕ, qPoch (q^2) (q^5) (n+1) ≠ 0 := by
      intro n
      rw [e451_qPoch_eq_finiteQPoch]
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^5) hq2 hq5 (n+1)
    have hPoch3 : ∀ n : ℕ, qPoch (q^3) (q^5) (n+1) ≠ 0 := by
      intro n
      rw [e451_qPoch_eq_finiteQPoch]
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^5) hq3 hq5 (n+1)
    have hS1 : Summable (ch04FiniteDenTerm 2 3 0 q) :=
      (e451_G_summable (q^2) (q^5) hq2 hq5).congr (fun n => (e451_C2a q n).symm)
    have hS2 : Summable (ch04FiniteDenTerm 3 7 2 q) :=
      ((e451_G_summable (q^3) (q^5) hq3 hq5).mul_left q).congr (fun n => (e451_C2b q n).symm)
    have hfC : eulerF (q^5) / ch04C q =
        (∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) -
          q * (∑' n : ℤ, ch04AlternatingTerm 15 13 0 q n) := by
      have h1 : eulerF (q^5) / ch04C q = eulerF (q^5) * (1 / ch04C q) := by ring
      rw [h1, h423]
      field_simp [hf]
    have hα1 : Summable (fun n : ℕ => ch04AlternatingTerm 15 (-7) 0 q (-(n:ℤ))) :=
      (e451_C5a q hq).congr (fun n => (e451_a_neg q n).symm)
    have hα2 : Summable (fun n : ℕ => ch04AlternatingTerm 15 (-7) 0 q (-(-(n+1:ℕ):ℤ))) :=
      (e451_C5d q hq).neg.congr (fun n => (e451_d_negneg q n).symm)
    have hαsplit : (∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) =
        (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n:ℤ)) -
          (∑' n : ℕ, ch04AlternatingTerm 15 23 8 q (n:ℤ)) := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun n => ch04AlternatingTerm 15 (-7) 0 q n)]
      change (∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q (-n)) = _
      rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => ch04AlternatingTerm 15 (-7) 0 q (-m)) hα1 hα2]
      have hsum1 : (∑' n : ℕ, ch04AlternatingTerm 15 (-7) 0 q (-(n:ℤ))) =
          (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n:ℤ)) :=
        tsum_congr (fun n => e451_a_neg q n)
      have hsum2 : (∑' n : ℕ, ch04AlternatingTerm 15 (-7) 0 q (- -((n:ℤ)+1))) =
          (∑' n : ℕ, -ch04AlternatingTerm 15 23 8 q (n:ℤ)) := by
        apply tsum_congr
        intro n
        have h : -((n:ℤ)+1) = -((n+1:ℕ):ℤ) := by push_cast; ring
        rw [h, e451_d_negneg q n]
      rw [hsum1, hsum2, tsum_neg]
      ring
    have hβ1 : Summable (fun n : ℕ => q * ch04AlternatingTerm 15 13 0 q (n:ℤ)) :=
      (e451_C5b q hq).congr (fun n => (e451_b_nat q n).symm)
    have hβ2 : Summable (fun n : ℕ => q * ch04AlternatingTerm 15 13 0 q (-((n:ℤ)+1))) := by
      have h : Summable (fun n : ℕ => -ch04AlternatingTerm 15 17 4 q (n:ℤ)) := by
        simpa using (e451_C5c q hq).neg
      refine h.congr (fun n => ?_)
      rw [e451_c_negSucc q n]
    have hβsplit : q * (∑' n : ℤ, ch04AlternatingTerm 15 13 0 q n) =
        (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n:ℤ)) -
          (∑' n : ℕ, ch04AlternatingTerm 15 17 4 q (n:ℤ)) := by
      rw [← tsum_mul_left]
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => q * ch04AlternatingTerm 15 13 0 q n) hβ1 hβ2]
      rw [tsum_congr (fun n => e451_b_nat q n)]
      rw [tsum_congr (fun n => e451_c_negSucc q n)]
      rw [tsum_neg]
      ring
    have hSdiff : (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n) -
        (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n) =
        ((∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n:ℤ)) -
          (∑' n : ℕ, ch04AlternatingTerm 15 23 8 q (n:ℤ))) -
        ((∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n:ℤ)) -
          (∑' n : ℕ, ch04AlternatingTerm 15 17 4 q (n:ℤ))) := by
      rw [e451_C4a q hq hq0, e451_C4b q hq hq0]
      rw [(e451_C5a q hq).tsum_add (e451_C5c q hq),
        (e451_C5b q hq).tsum_add (e451_C5d q hq)]
      ring
    refine ⟨hC, hPoch2, hS1, hPoch3, hS2, ?_⟩
    rw [hfC, hαsplit, hβsplit]
    exact hSdiff.symm
