-- Prove2me | solution 1 for ElliottHalberstam.decoupleConst_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.285222+00:00
-- url     : https://prove2.me/submissions/38b1af24-bcc2-4272-954f-be994d2f6e4c

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_e0.hex_9e.Thm_ElliottHalberstam_sum_inv_le_one_add_log
import Theorems.hex_b9.hex_d4.Thm_ElliottHalberstam_inv_one_sub_stdAddChar_le

section
open Finset

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- A sum over a complete set of residues `0, …, q − 1` is a sum over `ZMod q`. -/
theorem sum_range_zmod {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ n ∈ range q, f (n : ZMod q) = ∑ j : ZMod q, f j := by
  refine sum_nbij' (fun n ↦ (n : ZMod q)) ZMod.val (fun _ _ ↦ mem_univ _)
    (fun j _ ↦ mem_range.2 (ZMod.val_lt j)) (fun n hn ↦ ZMod.val_natCast_of_lt (mem_range.1 hn))
    (fun j _ ↦ ZMod.natCast_zmod_val j) (fun _ _ ↦ rfl)

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
theorem solution : decoupleConst P ≤ 2 + Real.log P := by
  have hP1 : 1 ≤ P := NeZero.pos P
  set g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) with hg
  have h1 : ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P ≤
      ∑ n ∈ range P, g n := by
    have hE : ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P =
        ∑ t : ZMod P, (if t = 0 then 0 else ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P) := by
      rw [← sum_erase (s := univ) (a := (0 : ZMod P))
        (f := fun t ↦ if t = 0 then 0 else ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P) (by simp)]
      exact sum_congr rfl fun t ht ↦ by rw [if_neg (mem_erase.1 ht).1]
    rw [hE]
    refine le_of_eq_of_le (sum_range_zmod (fun t : ZMod P ↦
      if t = 0 then 0 else ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P)).symm ?_
    refine sum_le_sum fun n hn ↦ ?_
    have hnP : n < P := mem_range.1 hn
    by_cases hn0 : n = 0
    · simp [hn0, hg]
    · have hne : (n : ZMod P) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      rw [if_neg hne, hg]
      simp only [if_neg hn0]
      exact inv_one_sub_stdAddChar_le (by omega) hnP
  have h2 : ∑ n ∈ range P, g n =
      1 / 4 * (∑ n ∈ Ico 1 P, (1 : ℝ) / n + ∑ n ∈ Ico 1 P, (1 : ℝ) / ((P - n : ℕ) : ℝ)) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < P), ← sum_add_distrib, mul_sum]
    have : g 0 = 0 := by simp [hg]
    rw [this, zero_add]
    refine sum_congr rfl fun n hn ↦ ?_
    have : n ≠ 0 := by have := (mem_Ico.1 hn).1; omega
    simp only [hg, if_neg this]
  have h3 : ∑ n ∈ Ico 1 P, (1 : ℝ) / ((P - n : ℕ) : ℝ) = ∑ n ∈ Ico 1 P, (1 : ℝ) / n := by
    have h := sum_Ico_reflect (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) 1 (m := P) (n := P) (by omega)
    rw [h]
    congr 2; omega
  have h4 : ∑ n ∈ Ico 1 P, (1 : ℝ) / n ≤ 1 + Real.log P :=
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.le_succ P))
      fun _ _ _ ↦ by positivity).trans (sum_inv_le_one_add_log hP1)
  rw [decoupleConst]
  rw [h2, h3] at h1
  linarith
