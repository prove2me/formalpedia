-- Prove2me | solution 1 for Erdos488.averaging
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:41:26.231853+00:00
-- url     : https://prove2.me/submissions/ed4ed04f-01f4-46d7-88ff-3c819d2d5450

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic
import Theorems.hex_ef.hex_50.Thm_Erdos488_inner_le

section
open Finset

open scoped Classical

namespace Erdos488

lemma primesBelow_62 : Nat.primesBelow 62 =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} := by
  decide

lemma W_eq : W = 770527199232000 / 5855632691117327 := by
  rw [W, primesBelow_62]
  norm_num [prod_insert]

lemma W_pos : 0 < W := by rw [W_eq]; norm_num

section window

variable (T : ℕ)

end window

end Erdos488
end

open Finset Real
open scoped Classical
open Erdos488
theorem solution (H : ∀ T Z : ℕ, 1 ≤ T → W * (67 * T - 1) * F T Z < 2 * #(Aset T))
    (Y : ℕ) :
    W * (67 - 1 / 66000) * (99 / 100) * #{u ∈ Ioc 6600000 Y | u ∈ S} ≤
      2 * 4.25 * #{u ∈ Ioc 66000 (67 * Y) | u ∈ S} := by
  set X : ℕ := 66000 with hXdef
  set U' := {u ∈ Ioc 6600000 Y | u ∈ S}
  set V := {u ∈ Ioc X (67 * Y) | u ∈ S}
  have hW := W_pos
  -- (a) the pointwise inequality, divided by `T`
  have ha : ∀ T ∈ Ico X Y, W * (67 - 1 / 66000) * F T Y ≤ 2 * (∑ _u ∈ Aset T, (1 / (T : ℝ))) := by
    intro T hT
    simp only [mem_Ico] at hT
    have hT1 : (66000 : ℝ) ≤ T := by exact_mod_cast hT.1
    have hTpos : (0 : ℝ) < T := by linarith
    have hF : 0 ≤ F T Y := sum_nonneg fun _ _ => by positivity
    have h := H T Y (by omega)
    rw [sum_const, nsmul_eq_mul]
    have hc : (67 - 1 / 66000 : ℝ) * T ≤ 67 * T - 1 := by
      have : (1 : ℝ) ≤ T / 66000 := by rw [le_div_iff₀ (by norm_num)]; linarith
      have e : (67 - 1 / 66000 : ℝ) * T = 67 * T - T / 66000 := by ring
      linarith
    have : W * (67 - 1 / 66000) * F T Y * T ≤ W * (67 * T - 1) * F T Y := by
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg hW.le hF)
      nlinarith
    rw [← le_div_iff₀ hTpos] at this
    calc W * (67 - 1 / 66000) * F T Y ≤ W * (67 * T - 1) * F T Y / T := this
      _ ≤ 2 * #(Aset T) / T := by gcongr
      _ = 2 * (#(Aset T) * (1 / T)) := by ring
  -- (b) lower bound for the left side
  have hb : (99 / 100 : ℝ) * #U' ≤ ∑ T ∈ Ico X Y, F T Y := by
    calc (99 / 100 : ℝ) * #U' = ∑ _u ∈ U', (99 / 100 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U', ∑ T ∈ Ico X Y, (if T < u then 1 / (u : ℝ) else 0) := by
          apply sum_le_sum
          intro u hu
          simp only [U', mem_filter, mem_Ioc] at hu
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hfil : (Ico X Y).filter (· < u) = Ico X u := by
            ext T; simp only [mem_filter, mem_Ico]; omega
          rw [hfil, Nat.card_Ico, Nat.cast_sub (by omega)]
          have hu' : (6600001 : ℝ) ≤ u := by exact_mod_cast hu.1.1
          rw [mul_one_div, le_div_iff₀ (by linarith)]
          simp only [hXdef]
          push_cast
          linarith
      _ = ∑ T ∈ Ico X Y, ∑ u ∈ U', (if T < u then 1 / (u : ℝ) else 0) := sum_comm
      _ ≤ ∑ T ∈ Ico X Y, F T Y := by
          apply sum_le_sum
          intro T hT
          rw [← sum_filter, F]
          apply sum_le_sum_of_subset_of_nonneg
          · intro u hu
            simp only [U', mem_filter, mem_Ioc] at hu ⊢
            exact ⟨⟨hu.2, hu.1.1.2⟩, hu.1.2⟩
          · intros; positivity
  -- (c) upper bound for the right side
  have hc : ∑ T ∈ Ico X Y, ∑ _u ∈ Aset T, (1 / (T : ℝ)) ≤ 4.25 * #V := by
    calc ∑ T ∈ Ico X Y, ∑ _u ∈ Aset T, (1 / (T : ℝ))
        ≤ ∑ T ∈ Ico X Y, ∑ u ∈ V, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) := by
          apply sum_le_sum
          intro T hT
          simp only [mem_Ico] at hT
          rw [← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro u hu
            simp only [Aset, V, mem_filter, mem_Ioc] at hu ⊢
            refine ⟨⟨⟨by omega, by omega⟩, hu.2⟩, by omega, by omega⟩
          · intro _ _ _; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ = ∑ u ∈ V, ∑ T ∈ Ico X Y, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) := sum_comm
      _ ≤ ∑ _u ∈ V, (4.25 : ℝ) := by
          apply sum_le_sum
          intro u hu
          simp only [V, mem_filter, mem_Ioc] at hu
          exact inner_le (by omega) _
      _ = 4.25 * #V := by rw [sum_const, nsmul_eq_mul, mul_comm]
  -- (d) combine
  have hkey : W * (67 - 1 / 66000) * (99 / 100) * #U' ≤ 2 * 4.25 * #V := by
    have hpos : 0 ≤ W * (67 - 1 / 66000) := mul_nonneg hW.le (by norm_num)
    calc W * (67 - 1 / 66000) * (99 / 100) * #U'
        = W * (67 - 1 / 66000) * ((99 / 100) * #U') := by ring
      _ ≤ W * (67 - 1 / 66000) * ∑ T ∈ Ico X Y, F T Y := mul_le_mul_of_nonneg_left hb hpos
      _ = ∑ T ∈ Ico X Y, W * (67 - 1 / 66000) * F T Y := by rw [mul_sum]
      _ ≤ ∑ T ∈ Ico X Y, 2 * (∑ _u ∈ Aset T, (1 / (T : ℝ))) := sum_le_sum ha
      _ = 2 * ∑ T ∈ Ico X Y, ∑ _u ∈ Aset T, (1 / (T : ℝ)) := by rw [mul_sum]
      _ ≤ 2 * (4.25 * #V) := by linarith
      _ = 2 * 4.25 * #V := by ring
  exact hkey
