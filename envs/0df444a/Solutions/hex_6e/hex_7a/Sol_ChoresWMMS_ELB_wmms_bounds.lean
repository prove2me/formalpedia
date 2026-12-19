-- Prove2me | solution 1 for ChoresWMMS.ELB.wmms_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:50:40.738698+00:00
-- url     : https://prove2.me/submissions/0e41093a-89a7-4d02-ba4d-b0e7f1959189

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound
import Theorems.hex_0e.hex_a3.Thm_ChoresWMMS_e_lb_staged_packing
import Theorems.hex_64.hex_6d.Thm_ChoresWMMS_e_lb_geometric_capacity

open Finset ChoresWMMS ChoresWMMS.ELB

namespace EWB

/-- Sum over nodes of groups `≤ ℓ` of a function of the group index. -/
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

theorem card_nodes_le (K ℓ : ℕ) (hℓ : ℓ < K) :
    ((univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ)).card : ℝ) = 2 ^ (ℓ + 1) - 1 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  have := sum_nodes_le K ℓ hℓ (fun _ => 1)
  simp only [Nat.cast_one] at this ⊢
  rw [this]
  simp only [mul_one]
  exact geom2 ℓ

/-- Total weight of groups `≤ ℓ` is `t g^ℓ`. -/
theorem sum_weight (t : ℕ) (ht : 1 ≤ t) (ℓ : ℕ) :
    ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * (if b = 0 then (t : ℝ) else g t ^ (b - 1) / 2 ^ b) =
      t * g t ^ ℓ := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have htne : (t : ℝ) ≠ 0 := htpos.ne'
    rw [mul_div_cancel₀ _ h2, pow_succ]
    unfold g
    field_simp
    all_goals (try ring)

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


theorem g_ge_one (t : ℕ) (ht : 1 ≤ t) : 1 ≤ g t := by
  unfold g; have : (0 : ℝ) < t := by exact_mod_cast ht
  have := one_div_pos.mpr this; linarith

theorem g_le_two (t : ℕ) (ht : 1 ≤ t) : g t ≤ 2 := by
  unfold g; have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
  linarith

theorem q_pos (t : ℕ) (ht : 1 ≤ t) : 0 < q t := by
  unfold q; exact pow_pos (lt_of_lt_of_le one_pos (g_ge_one t ht)) _

theorem three_q_le (t : ℕ) (ht : 4 ≤ t) : 3 * q t ≤ t := by
  have := e_lb_geometric_capacity t ht 0
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at this
  unfold q; unfold g; linarith

/-- The capacity condition at level `ℓ` for an agent of group `a`. -/
theorem core_ineq (t : ℕ) (ht : 4 ≤ t) (a ℓ : ℕ) :
    q t * (if a = 0 then 1 else g t ^ (a - 1)) *
        (if ℓ < a then ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a
          else ((2 : ℝ) ^ (a + 1) - 1) / 2 ^ a + ((ℓ - a : ℕ) : ℝ)) +
      (2 ^ (ℓ + 1) - 1) * (q t * (if a = 0 then 1 else g t ^ (a - 1)) / 2 ^ max a ℓ) ≤
      t * g t ^ ℓ := by
  have hg1 := g_ge_one t (by omega)
  have hg2 := g_le_two t (by omega)
  have hq := q_pos t (by omega)
  have h3q := three_q_le t ht
  have hgl : 0 < g t ^ ℓ := pow_pos (by linarith) _
  by_cases hla : ℓ < a
  · have ha0 : a ≠ 0 := by omega
    rw [if_neg ha0, if_pos hla, max_eq_left hla.le]
    obtain ⟨d, hd⟩ : ∃ d, a - 1 = ℓ + d := ⟨a - 1 - ℓ, by omega⟩
    have ha : a = ℓ + 1 + d := by omega
    have h2a : (0 : ℝ) < 2 ^ a := by positivity
    have h2d : (0 : ℝ) < 2 ^ d := by positivity
    have e : q t * g t ^ (a - 1) * (((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a) +
        (2 ^ (ℓ + 1) - 1) * (q t * g t ^ (a - 1) / 2 ^ a) =
        2 * q t * (g t ^ (a - 1) * (((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a)) := by ring
    rw [e]
    have hgd : g t ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by linarith) hg2 d
    have hb : g t ^ (a - 1) * (((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a) ≤ g t ^ ℓ := by
      have h1 : ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a ≤ 1 / 2 ^ d := by
        rw [div_le_div_iff₀ h2a h2d, ha, pow_add (2 : ℝ) (ℓ + 1) d]; nlinarith
      have h1' : 0 ≤ ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a := by
        apply div_nonneg _ h2a.le
        have : (1 : ℝ) ≤ 2 ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
        linarith
      calc g t ^ (a - 1) * (((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a)
          ≤ g t ^ (a - 1) * (1 / 2 ^ d) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
        _ = g t ^ ℓ * (g t ^ d / 2 ^ d) := by rw [hd, pow_add]; ring
        _ ≤ g t ^ ℓ * 1 := by
            apply mul_le_mul_of_nonneg_left _ hgl.le
            rw [div_le_one h2d]; exact hgd
        _ = g t ^ ℓ := mul_one _
    have : 2 * q t * g t ^ ℓ ≤ t * g t ^ ℓ := by nlinarith
    nlinarith
  · push Not at hla
    rw [if_neg (show ¬ ℓ < a by omega), max_eq_right hla]
    have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
    have h2a : (0 : ℝ) < 2 ^ a := by positivity
    have hsec : ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ ℓ ≤ 2 := by
      rw [div_le_iff₀ h2l, pow_succ]; linarith
    have hP : ((2 : ℝ) ^ (a + 1) - 1) / 2 ^ a = 2 - 1 / 2 ^ a := by
      field_simp; ring
    have hla' : ((ℓ - a : ℕ) : ℝ) = (ℓ : ℝ) - a := by push_cast [hla]; ring
    rw [hP, hla']
    set A := q t * (if a = 0 then 1 else g t ^ (a - 1)) with hA
    have hApos : 0 < A := by
      rw [hA]; split_ifs
      · linarith
      · exact mul_pos hq (pow_pos (by linarith) _)
    have hsec' : (2 ^ (ℓ + 1) - 1) * (A / 2 ^ ℓ) ≤ 2 * A := by
      have : (2 ^ (ℓ + 1) - 1) * (A / 2 ^ ℓ) = A * (((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ ℓ) := by ring
      rw [this]; nlinarith
    by_cases ha0 : a = 0
    · subst ha0
      simp only [if_pos, mul_one] at hA
      have hgc : q t * ((ℓ : ℝ) + 3) ≤ t * g t ^ ℓ := e_lb_geometric_capacity t ht ℓ
      have : A * (2 - 1 / 2 ^ 0 + ((ℓ : ℝ) - (0 : ℕ))) + 2 * A ≤ t * g t ^ ℓ := by
        simp only [pow_zero, div_one, Nat.cast_zero, sub_zero]
        rw [hA]; nlinarith
      linarith
    · have hAe : A = q t * g t ^ (a - 1) := by rw [hA, if_neg ha0]
      have hgc : q t * (((ℓ - a + 1 : ℕ) : ℝ) + 3) ≤ t * g t ^ (ℓ - a + 1) :=
        e_lb_geometric_capacity t ht (ℓ - a + 1)
      have hcast : ((ℓ - a + 1 : ℕ) : ℝ) = (ℓ : ℝ) - a + 1 := by push_cast [hla]; ring
      rw [hcast] at hgc
      have hpow : g t ^ (ℓ - a + 1) * g t ^ (a - 1) = g t ^ ℓ := by
        rw [← pow_add]; congr 1; omega
      have hga : 0 ≤ g t ^ (a - 1) := pow_nonneg (by linarith) _
      have h1a : (0 : ℝ) ≤ 1 / 2 ^ a := by positivity
      have hmain : A * (2 - 1 / 2 ^ a + ((ℓ : ℝ) - a)) + 2 * A ≤ t * g t ^ ℓ := by
        have e1 : A * (2 - 1 / 2 ^ a + ((ℓ : ℝ) - a)) + 2 * A ≤ A * ((ℓ : ℝ) - a + 1 + 3) := by
          nlinarith
        have e2 : A * ((ℓ : ℝ) - a + 1 + 3) ≤ t * g t ^ ℓ := by
          rw [hAe, ← hpow]
          calc q t * g t ^ (a - 1) * ((ℓ : ℝ) - a + 1 + 3)
              = (q t * ((ℓ : ℝ) - a + 1 + 3)) * g t ^ (a - 1) := by ring
            _ ≤ (t * g t ^ (ℓ - a + 1)) * g t ^ (a - 1) := by
                apply mul_le_mul_of_nonneg_right _ hga; linarith
            _ = t * (g t ^ (ℓ - a + 1) * g t ^ (a - 1)) := by ring
        linarith
      linarith

end EWB

open EWB in
theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (x : Node K) :
    WMMS (inst t K) x ≤
      if (x.1 : ℕ) = 0 then (t : ℝ) / q t else 1 / (q t * 2 ^ (x.1 : ℕ)) := by
  classical
  set a : ℕ := (x.1 : ℕ) with ha_def
  have haK : a < K := x.1.isLt
  have hg1 := g_ge_one t (by omega)
  have hq := q_pos t (by omega)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set A : ℝ := q t * (if a = 0 then 1 else g t ^ (a - 1)) with hA
  have hApos : 0 < A := by
    rw [hA]; split_ifs
    · linarith
    · exact mul_pos hq (pow_pos (by linarith) _)
  have hwpos : ∀ y : Node K, 0 < weight t y := by
    intro y; unfold weight; split_ifs
    · exact htpos
    · exact div_pos (pow_pos (by linarith) _) (by positivity)
  have hwf : ∀ y : Node K, weight t y =
      (fun b : ℕ => if b = 0 then (t : ℝ) else g t ^ (b - 1) / 2 ^ b) (y.1 : ℕ) := by
    intro y; rfl
  -- staged packing
  obtain ⟨f, -, hf⟩ := e_lb_staged_packing (B := Node K) (I := Node K)
    (fun y => weight t y) (fun y => (hwpos y).le) (fun h => (h.1 : ℕ)) (K - 1)
    (fun h => by have := h.1.isLt; omega)
    (fun ℓ => univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ))
    (fun ℓ ℓ' hll y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega)
    (fun h => A * cost x h) (fun h => mul_pos hApos (by unfold cost; positivity))
    (fun ℓ => A / 2 ^ max a ℓ)
    (fun h => by unfold cost; rw [mul_one_div])
    (by
      intro ℓ hℓ
      have hℓK : ℓ < K := by omega
      have h1 : ∑ k ∈ univ.filter (fun k : Node K => (k.1 : ℕ) ≤ ℓ), A * cost x k =
          A * ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * (1 / 2 ^ max a b) := by
        rw [← Finset.mul_sum]; congr 1
        exact sum_nodes_le K ℓ hℓK (fun b => 1 / 2 ^ max a b)
      have h2 := card_nodes_le K ℓ hℓK
      have h3 : ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ), weight t y = t * g t ^ ℓ :=
        (sum_nodes_le K ℓ hℓK (fun b : ℕ => if b = 0 then (t : ℝ) else g t ^ (b - 1) / 2 ^ b)).trans
          (sum_weight t (by omega) ℓ)
      rw [h1, h2, h3, sum_cost a ℓ]
      exact core_ineq t ht a ℓ)
  -- unfairness of f is at most 1/A
  have hU : unfairness (inst t K) x f ≤ 1 / A := by
    unfold unfairness
    apply Finset.sup'_le; intro y _
    have hy := hf y
    have hc : (inst t K).cost x (bundle f y) = (1 / A) * ∑ k ∈ univ.filter (fun k => f k = y),
        A * cost x k := by
      unfold Instance.cost bundle inst
      rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hApos.ne', one_mul]
    rw [hc, div_le_iff₀ (show 0 < (inst t K).w y from hwpos y)]
    show 1 / A * _ ≤ 1 / A * weight t y
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hW : WMMS (inst t K) x ≤ weight t x * (1 / A) := by
    unfold WMMS
    exact mul_le_mul_of_nonneg_left (le_trans (Finset.inf'_le _ (mem_univ f)) hU) (hwpos x).le
  refine le_trans hW (le_of_eq ?_)
  unfold weight
  rw [← ha_def, hA]
  by_cases ha0 : a = 0
  · rw [if_pos ha0, if_pos ha0, if_pos ha0]; field_simp
  · rw [if_neg ha0, if_neg ha0, if_neg ha0]
    have : 0 < g t ^ (a - 1) := pow_pos (by linarith) _
    field_simp
