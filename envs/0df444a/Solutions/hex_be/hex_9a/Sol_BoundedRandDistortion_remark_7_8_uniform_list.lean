-- Prove2me | solution 1 for BoundedRandDistortion.remark_7_8_uniform_list
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:27:54.776937+00:00
-- url     : https://prove2.me/submissions/133b4d64-bf3f-4bed-a376-8034228c3390

import Definitions.hex_7b.hex_4c.Def_BoundedRandDistortion_RandomizedRule
import Theorems.hex_68.hex_39.Thm_BoundedRandDistortion_corollary_7_7_constant_support

open BoundedRandDistortion
open scoped Classical

private noncomputable def rounded {C : Type} [Fintype C] (D : C → ℝ) (m : ℕ) :=
  (Finset.univ : Finset C).toList.flatMap fun j => List.replicate ⌊(m:ℝ) * D j⌋₊ j

private theorem rounded_bounds {C : Type} [Fintype C] {D : C → ℝ} (hD : IsLottery D)
    (m N : ℕ) (hs : supportCard D ≤ N) :
    ((m:ℝ) - N ≤ (rounded D m).length) ∧ (rounded D m).length ≤ m ∧
      ∀ j, ((rounded D m).count j : ℝ) ≤ m * D j := by
  classical
  let n (j : C) := ⌊(m:ℝ) * D j⌋₊
  have hn (j : C) : (n j : ℝ) ≤ m * D j :=
    Nat.floor_le (mul_nonneg (by positivity) (hD.1 j))
  have hl : (rounded D m).length = ∑ j, n j := by
    simp only [rounded, List.length_flatMap, List.length_replicate, Finset.sum_map_toList, n]
  have hm : (∑ j, (m:ℝ) * D j) = m := by rw [← Finset.mul_sum, hD.2, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl, Nat.cast_sum]
    have per (j : C) : (m:ℝ) * D j ≤ n j + (if D j ≠ 0 then (1:ℝ) else 0) := by
      by_cases he : D j = 0
      · simp [he]
      · rw [if_pos he]
        exact (Nat.lt_floor_add_one _).le
    have su := Finset.sum_le_sum (s := Finset.univ) (fun j _ => per j)
    rw [hm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at su
    unfold supportCard at hs
    have hs' := (Nat.cast_le (α := ℝ)).mpr hs
    linarith
  · rw [hl]
    have su := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hn j)
    rw [hm, ← Nat.cast_sum] at su
    exact_mod_cast su
  · intro j
    have hh : (rounded D m).count j = n j := by
      rw [rounded, List.count_flatMap, Finset.sum_map_toList]
      simp [List.count_replicate, n]
    rw [hh]
    exact hn j

theorem solution :
    ∃ N : ℕ, ∃ c : ℝ, c < 3 ∧
      ∃ g : ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C],
          Election V C → List C,
        (∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C] (E : Election V C),
          1 ≤ (g V C E).length ∧ (g V C E).length ≤ N) ∧
        RuleDistortionAtMost (fun V C _ _ _ _ E => listLottery (g V C E)) c := by
  classical
  obtain ⟨N, c, hc, f, hf, hs, hd⟩ := corollary_7_7_constant_support
  let a := max c 1
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _)
  have ha : a < 3 := max_lt hc (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N:ℝ) (3 * N / (3-a)))
  have hden : 0 < (m:ℝ) - N := sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hm)
  have htop := (div_lt_iff₀ (sub_pos.mpr ha)).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  let g := fun (V C : Type) [fv : Fintype V] [fc : Fintype C] [nv : Nonempty V] [nc : Nonempty C]
      (E : Election V C) => rounded (f V C E) m
  refine ⟨m, m * a / (m - (N:ℝ)), (div_lt_iff₀ hden).mpr (by linarith), g, ?_, ?_⟩
  · intro V C _ _ _ _ E
    obtain ⟨hl, hu, _⟩ := rounded_bounds (hf V C E) m N (hs V C E)
    exact ⟨Nat.cast_pos.mp (hden.trans_le hl), hu⟩
  · intro V C _ _ _ _ E d hp hcd i
    let D := f V C E
    let l := rounded D m
    obtain ⟨hl, _, hr⟩ := rounded_bounds (hf V C E) m N (hs V C E)
    have pos (j : C) : 0 ≤ socialCost d j :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => hp.1 _ _)) (by positivity)
    have hle : expectedCost d D ≤ a * socialCost d i :=
      (hd V C E d hp hcd i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pos i))
    have hL : 0 < (l.length : ℝ) := hden.trans_le hl
    change expectedCost d (listLottery l) ≤ _
    calc
      _ = (∑ j, (l.count j : ℝ) * socialCost d j) / l.length := by
        simp only [expectedCost, listLottery, div_mul_eq_mul_div, Finset.sum_div]
      _ ≤ (m * a * socialCost d i) / l.length := by
        apply div_le_div_of_nonneg_right _ hL.le
        calc
          _ ≤ ∑ j, ((m:ℝ) * D j) * socialCost d j :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hr j) (pos j))
          _ = m * expectedCost d D := by simp only [expectedCost, Finset.mul_sum, mul_assoc]
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (pos i)) hden hl
