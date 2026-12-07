-- Prove2me | solution 1 for VLearning.CCE.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:30:01.686861+00:00
-- url     : https://prove2.me/submissions/9d5c7799-aa59-400e-9f3b-ba4b88af35bd

import Mathlib
import Definitions.hex_f6.hex_22.Def_VLearning_CCE_WeightedBandit

open Finset VLearning.CCE

namespace VLearningLemma10Aux

lemma lr_pos (H j : ℕ) (hH : 1 ≤ H) : 0 ≤ lr H j := by
  unfold lr; positivity

lemma one_sub_lr (H j : ℕ) (hH : 1 ≤ H) :
    1 - lr H j = ((j : ℝ) - 1) / ((H : ℝ) + j) := by
  have : (0 : ℝ) < (H : ℝ) + j := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    positivity
  unfold lr; field_simp; ring

lemma one_sub_lr_succ (H t : ℕ) (hH : 1 ≤ H) :
    1 - lr H (t + 1) = (t : ℝ) / ((H : ℝ) + t + 1) := by
  rw [one_sub_lr H _ hH]; push_cast; ring_nf

lemma one_sub_lr_nonneg (H j : ℕ) (hH : 1 ≤ H) (hj : 1 ≤ j) : 0 ≤ 1 - lr H j := by
  rw [one_sub_lr H j hH]
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have : (1 : ℝ) ≤ H := by exact_mod_cast hH
  apply div_nonneg <;> linarith

lemma lrW_nonneg (H t i : ℕ) (hH : 1 ≤ H) (hi : 1 ≤ i) : 0 ≤ lrW H t i := by
  unfold lrW
  rw [if_neg (by omega)]
  apply mul_nonneg (lr_pos H i hH)
  apply prod_nonneg
  intro j hj
  rw [mem_Ioc] at hj
  exact one_sub_lr_nonneg H j hH (by omega)

lemma lrW_self (H t : ℕ) (ht : 1 ≤ t) : lrW H t t = lr H t := by
  unfold lrW; rw [if_neg (by omega)]; simp

lemma lrW_succ (H t i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
    lrW H (t + 1) i = (1 - lr H (t + 1)) * lrW H t i := by
  unfold lrW
  rw [if_neg (by omega), if_neg (by omega), prod_Ioc_succ_top hit]
  ring

lemma sum_succ (H t : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Icc 1 (t + 1), lrW H (t + 1) i * g i =
      (1 - lr H (t + 1)) * ∑ i ∈ Icc 1 t, lrW H t i * g i + lr H (t + 1) * g (t + 1) := by
  rw [sum_Icc_succ_top (by omega), lrW_self H (t + 1) (by omega), mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  rw [lrW_succ H t i hi.1 hi.2]; ring

lemma sum_one (H t : ℕ) (ht : 1 ≤ t) : ∑ i ∈ Icc 1 t, lrW H t i = 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    have : (H : ℝ) + 1 ≠ 0 := by positivity
    simp [lrW_self H 1 le_rfl, lr, this]
  | succ t ht ih =>
    have := sum_succ H t (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ih]; ring

lemma max_bound (H t : ℕ) (hH : 1 ≤ H) (ht : 1 ≤ t) :
    ∀ i ∈ Icc 1 t, lrW H t i ≤ ((H : ℝ) + 1) / ((H : ℝ) + t) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    have : i = 1 := by simp at hi; omega
    subst this
    rw [lrW_self H 1 le_rfl]; unfold lr; simp
  | succ t ht ih =>
    intro i hi
    rw [mem_Icc] at hi
    rcases Nat.lt_or_ge t i with h | h
    · have : i = t + 1 := by omega
      subst this
      rw [lrW_self H (t + 1) (by omega)]; unfold lr; push_cast; rfl
    · rw [lrW_succ H t i hi.1 h, one_sub_lr_succ H t hH]
      have hb := ih i (mem_Icc.mpr ⟨hi.1, h⟩)
      have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have h0 := lrW_nonneg H t i hH hi.1
      push_cast
      calc (t : ℝ) / ((H : ℝ) + t + 1) * lrW H t i
          ≤ (t : ℝ) / ((H : ℝ) + t + 1) * (((H : ℝ) + 1) / ((H : ℝ) + t)) := by
            apply mul_le_mul_of_nonneg_left hb; positivity
        _ ≤ ((H : ℝ) + 1) / ((H : ℝ) + (t + 1)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            have h3 : (0 : ℝ) ≤ ((H : ℝ) + 1) * ((H : ℝ) + t + 1) * H := by positivity
            nlinarith


lemma lr_succ (H t : ℕ) : lr H (t + 1) = ((H : ℝ) + 1) / ((H : ℝ) + t + 1) := by
  unfold lr; push_cast; ring_nf

lemma sqrt_upper (H t : ℕ) (hH : 1 ≤ H) (ht : 1 ≤ t) :
    ∑ i ∈ Icc 1 t, lrW H t i * (1 / Real.sqrt i) ≤ 2 / Real.sqrt t := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  induction t, ht using Nat.le_induction with
  | base =>
    simp [lrW_self H 1 le_rfl, lr]
    have : (H : ℝ) + 1 ≠ 0 := by positivity
    rw [div_self this]; norm_num
  | succ t ht ih =>
    rw [sum_succ]
    have h1 := one_sub_lr_nonneg H (t + 1) hH (by omega)
    have h2 : (1 - lr H (t + 1)) * ∑ i ∈ Icc 1 t, lrW H t i * (1 / Real.sqrt i) ≤
        (1 - lr H (t + 1)) * (2 / Real.sqrt t) := mul_le_mul_of_nonneg_left ih h1
    refine le_trans (add_le_add_left h2 _) ?_
    rw [one_sub_lr_succ H t hH, lr_succ]
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    set s := Real.sqrt t with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hss : s ^ 2 = t := Real.sq_sqrt (by linarith)
    have hu : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hu]
    set u := Real.sqrt ((t : ℝ) + 1) with hu'
    have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have huu : u ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
    have key : 2 * s * u ≤ 2 * t + 1 := by nlinarith [sq_nonneg (s - u)]
    have hD : (0 : ℝ) < H + t + 1 := by linarith
    rw [← hss] at hD ⊢
    rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : 0 ≤ (H + s ^ 2 + 1) * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * s * u + (H + 1) ≤ 2 * (H + s ^ 2 + 1) by
      nlinarith) (mul_nonneg hk hD.le)]

lemma inv_upper (H t : ℕ) (hH : 1 ≤ H) (ht : 1 ≤ t) :
    ∑ i ∈ Icc 1 t, lrW H t i * (1 / (i : ℝ)) ≤ 2 / (t : ℝ) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  induction t, ht using Nat.le_induction with
  | base =>
    simp [lrW_self H 1 le_rfl, lr]
    have : (H : ℝ) + 1 ≠ 0 := by positivity
    rw [div_self this]; norm_num
  | succ t ht ih =>
    rw [sum_succ]
    have h1 := one_sub_lr_nonneg H (t + 1) hH (by omega)
    have h2 : (1 - lr H (t + 1)) * ∑ i ∈ Icc 1 t, lrW H t i * (1 / (i : ℝ)) ≤
        (1 - lr H (t + 1)) * (2 / (t : ℝ)) := mul_le_mul_of_nonneg_left ih h1
    refine le_trans (add_le_add_left h2 _) ?_
    rw [one_sub_lr_succ H t hH, lr_succ]
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : 0 ≤ ((H : ℝ) + t + 1) * t * (H + t + 1) * (t + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) * (t + 1) + (H + 1) ≤ 2 * (H + t + 1) by
      linarith) hk]

lemma lower (H t : ℕ) (hH : 1 ≤ H) (ht : 1 ≤ t) (g : ℕ → ℝ) (c : ℝ)
    (hg : ∀ i ∈ Icc 1 t, c ≤ g i) : c ≤ ∑ i ∈ Icc 1 t, lrW H t i * g i := by
  calc c = ∑ i ∈ Icc 1 t, lrW H t i * c := by rw [← sum_mul, sum_one H t ht, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hg i hi) (lrW_nonneg H t i hH (mem_Icc.mp hi).1)


lemma tail_succ (H i n : ℕ) (hH : 1 ≤ H) (hi : 1 ≤ i) :
    ((H : ℝ) + i + n + 1) * lrW H (i + (n + 1)) i = ((i : ℝ) + n) * lrW H (i + n) i := by
  rw [← add_assoc, lrW_succ H (i + n) i hi (by omega), one_sub_lr_succ H (i + n) hH]
  have : (0 : ℝ) < H + ↑(i + n) + 1 := by positivity
  push_cast at this ⊢
  field_simp
  ring

lemma tail_partial (H i : ℕ) (hH : 1 ≤ H) (hi : 1 ≤ i) (N : ℕ) :
    (H : ℝ) * ∑ n ∈ range N, lrW H (i + n) i = ((H : ℝ) + 1) - ((H : ℝ) + i + N) * lrW H (i + N) i := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, add_zero, CharP.cast_eq_zero]
    rw [lrW_self H i hi]; unfold lr
    have : (0 : ℝ) < H + i := by positivity
    field_simp; ring
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have := tail_succ H i N hH hi
    push_cast
    linarith

lemma tail_decay (H i : ℕ) (hH : 1 ≤ H) (hi : 1 ≤ i) (N : ℕ) :
    ((i : ℝ) + N) * ((i : ℝ) + N + 1) * lrW H (i + N) i ≤ (i : ℝ) * (i + 1) * lrW H i i := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  induction N with
  | zero => simp
  | succ N ih =>
    have h := tail_succ H i N hH hi
    have h0 := lrW_nonneg H (i + N) i hH hi
    have h1 := lrW_nonneg H (i + (N + 1)) i hH hi
    push_cast
    have hiN : (1 : ℝ) ≤ i + N := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    have hle : ((i : ℝ) + (N + 1)) * ((i : ℝ) + (N + 1) + 1) * lrW H (i + (N + 1)) i ≤
        ((i : ℝ) + N + 1) * (((H : ℝ) + i + N + 1) * lrW H (i + (N + 1)) i) := by
      have : ((i : ℝ) + (N + 1) + 1) ≤ (H : ℝ) + i + N + 1 := by linarith
      have hp : (0 : ℝ) ≤ ((i : ℝ) + N + 1) * lrW H (i + (N + 1)) i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hp]
    rw [h] at hle
    nlinarith

lemma tail_hasSum (H i : ℕ) (hH : 1 ≤ H) (hi : 1 ≤ i) :
    HasSum (fun n : ℕ => lrW H (i + n) i) (1 + 1 / (H : ℝ)) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => lrW_nonneg H (i + n) i hH hi)]
  set K := (i : ℝ) * (i + 1) * lrW H i i
  have hx : Filter.Tendsto (fun N : ℕ => ((H : ℝ) + i + N) * lrW H (i + N) i) Filter.atTop
      (nhds 0) := by
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (((H : ℝ) + 1) * K)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
    · intro N
      have := lrW_nonneg H (i + N) i hH hi
      positivity
    · intro N
      have h0 := lrW_nonneg H (i + N) i hH hi
      have hd := tail_decay H i hH hi N
      have hN : (0 : ℝ) ≤ N := by positivity
      show ((H : ℝ) + i + N) * lrW H (i + N) i ≤ ((H : ℝ) + 1) * K * (1 / ((N : ℝ) + 1))
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have e1 : ((H : ℝ) + i + N) ≤ ((H : ℝ) + 1) * (i + N) := by nlinarith
      have e2 : ((H : ℝ) + i + N) * lrW H (i + N) i ≤ ((H : ℝ) + 1) * (i + N) * lrW H (i + N) i :=
        mul_le_mul_of_nonneg_right e1 h0
      have e3 : (N : ℝ) + 1 ≤ i + N + 1 := by linarith
      have hp : 0 ≤ ((H : ℝ) + i + N) * lrW H (i + N) i := by positivity
      have hq : 0 ≤ ((H : ℝ) + 1) * ((i : ℝ) + N) * lrW H (i + N) i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e3 hp, mul_le_mul_of_nonneg_right e2
        (show (0 : ℝ) ≤ i + N + 1 by positivity)]
  have hHpos : (H : ℝ) ≠ 0 := by positivity
  have hs : (fun N : ℕ => ∑ n ∈ range N, lrW H (i + n) i) =
      fun N : ℕ => (((H : ℝ) + 1) - ((H : ℝ) + i + N) * lrW H (i + N) i) / H := by
    funext N
    rw [← tail_partial H i hH hi N]; field_simp
  rw [hs]
  have := (hx.const_sub ((H : ℝ) + 1)).div_const (H : ℝ)
  rw [sub_zero] at this
  convert this using 2
  field_simp

end VLearningLemma10Aux

open VLearningLemma10Aux in
theorem solution (H : ℕ) (hH : 1 ≤ H) :
    (∀ t : ℕ, 1 ≤ t →
      1 / Real.sqrt t ≤ ∑ i ∈ Icc 1 t, lrW H t i / Real.sqrt i ∧
      ∑ i ∈ Icc 1 t, lrW H t i / Real.sqrt i ≤ 2 / Real.sqrt t ∧
      1 / (t : ℝ) ≤ ∑ i ∈ Icc 1 t, lrW H t i / i ∧
      ∑ i ∈ Icc 1 t, lrW H t i / i ≤ 2 / (t : ℝ)) ∧
    (∀ t : ℕ, 1 ≤ t →
      (∀ i ∈ Icc 1 t, lrW H t i ≤ 2 * (H : ℝ) / t) ∧
      ∑ i ∈ Icc 1 t, lrW H t i ^ 2 ≤ 2 * (H : ℝ) / t) ∧
    (∀ i : ℕ, 1 ≤ i → HasSum (fun n : ℕ => lrW H (i + n) i) (1 + 1 / (H : ℝ))) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have ediv : ∀ (t : ℕ) (g : ℕ → ℝ), ∑ i ∈ Icc 1 t, lrW H t i / g i =
      ∑ i ∈ Icc 1 t, lrW H t i * (1 / g i) := fun t g =>
    sum_congr rfl (fun i _ => div_eq_mul_one_div _ _)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun i hi => tail_hasSum H i hH hi⟩
  · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have e1 := ediv t (fun i => Real.sqrt i)
    have e2 := ediv t (fun i => (i : ℝ))
    rw [e1, e2]
    refine ⟨lower H t hH ht _ _ ?_, sqrt_upper H t hH ht, lower H t hH ht _ _ ?_, inv_upper H t hH ht⟩
    · intro i hi
      rw [mem_Icc] at hi
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
      exact Real.sqrt_le_sqrt (by exact_mod_cast hi.2)
    · intro i hi
      rw [mem_Icc] at hi
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
      exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hi.2)
  · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hM : ((H : ℝ) + 1) / ((H : ℝ) + t) ≤ 2 * (H : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hmax := max_bound H t hH ht
    refine ⟨fun i hi => (hmax i hi).trans hM, ?_⟩
    calc ∑ i ∈ Icc 1 t, lrW H t i ^ 2
        ≤ ∑ i ∈ Icc 1 t, lrW H t i * (((H : ℝ) + 1) / ((H : ℝ) + t)) := by
          apply sum_le_sum
          intro i hi
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hmax i hi) (lrW_nonneg H t i hH (mem_Icc.mp hi).1)
      _ = ((H : ℝ) + 1) / ((H : ℝ) + t) := by rw [← sum_mul, sum_one H t ht, one_mul]
      _ ≤ _ := hM
