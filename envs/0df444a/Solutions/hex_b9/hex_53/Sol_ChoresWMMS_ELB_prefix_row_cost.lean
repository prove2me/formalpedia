-- Prove2me | solution 1 for ChoresWMMS.ELB.prefix_row_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:08:41.100218+00:00
-- url     : https://prove2.me/submissions/092954fb-2e45-4400-89ae-8932c3a4aec1

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open Finset ChoresWMMS ChoresWMMS.ELB

namespace ChoresWMMS.ELB.PRC

theorem sum_nodes_le (K ℓ : ℕ) (hℓ : ℓ < K) (F : ℕ → ℝ) :
    ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ), F (y.1 : ℕ) =
      ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * F b := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((2 ^ a : ℕ) : ℝ) * if a ≤ ℓ then F a else 0) K]
  rw [← Finset.sum_range_add_sum_Ico _ (show ℓ + 1 ≤ K by omega)]
  have h2 : ∑ k ∈ Ico (ℓ + 1) K, ((2 ^ k : ℕ) : ℝ) * (if k ≤ ℓ then F k else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_Ico] at hk; rw [if_neg (by omega), mul_zero]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk; rw [if_pos (by omega)]; push_cast; ring

theorem geom2 (ℓ : ℕ) : ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b = 2 ^ (ℓ + 1) - 1 := by
  induction ℓ with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- `P(ℓ) = ∑_{b ≤ ℓ} 2^b / 2^max(a,b)`. -/
theorem sum_cost (a ℓ : ℕ) :
    ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * (1 / 2 ^ max a b) =
      if ℓ < a then ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a
      else ((2 : ℝ) ^ (a + 1) - 1) / 2 ^ a + ((ℓ - a : ℕ) : ℝ) := by
  have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
  induction ℓ with
  | zero =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; norm_num
    · rw [if_pos ha]; simp [max_eq_left ha.le]
      all_goals (try ring)
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : n + 1 < a
    · rw [if_pos (by omega), if_pos h1, max_eq_left h1.le]
      field_simp
      all_goals (try ring)
    · by_cases h2 : n + 1 = a
      · rw [if_pos (by omega), if_neg h1, max_eq_left (le_of_eq h2)]
        subst h2
        simp only [Nat.sub_self, Nat.cast_zero, add_zero]
        field_simp
        all_goals (try ring)
      · rw [if_neg (by omega), if_neg h1, max_eq_right (by omega)]
        have : (n + 1 - a : ℕ) = (n - a : ℕ) + 1 := by omega
        rw [this]; push_cast
        field_simp
        all_goals (try ring)


end ChoresWMMS.ELB.PRC

open ChoresWMMS.ELB.PRC in
theorem solution (t K : ℕ) (x : Node K) (ℓ : ℕ) (hℓ : ℓ < K) (hx : (x.1 : ℕ) ≤ ℓ) :
    (inst t K).cost x (univ.filter (fun h : Node K => (h.1 : ℕ) ≤ ℓ)) =
      2 - 1 / 2 ^ (x.1 : ℕ) + ((ℓ - (x.1 : ℕ) : ℕ) : ℝ) := by
  unfold Instance.cost
  have h1 := sum_nodes_le K ℓ hℓ (fun b => 1 / 2 ^ max (x.1 : ℕ) b)
  have h2 := sum_cost (x.1 : ℕ) ℓ
  rw [if_neg (by omega)] at h2
  show ∑ h ∈ _, cost x h = _
  unfold cost
  rw [h1, h2]
  have : (2 : ℝ) ^ (x.1 : ℕ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
