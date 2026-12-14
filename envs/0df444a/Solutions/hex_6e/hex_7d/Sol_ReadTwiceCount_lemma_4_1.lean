-- Prove2me | solution 1 for ReadTwiceCount.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:59.92614+00:00
-- url     : https://prove2.me/submissions/f7bb8156-9eec-409f-879d-9bec52ef652b

import Mathlib
import Definitions.hex_9d.hex_9d.Def_ReadTwiceCount_Descriptor

open ReadTwiceCount Finset Real

private lemma combine_factors {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    √p * (1 - a) + √a * (1 - p) ≤ 1 - a * p := by
  have h₁ := Real.sqrt_le_one.mpr ha'
  have h₂ := Real.sqrt_le_one.mpr hp'
  have h₃ : √a * √p ≤ 1 := (mul_le_of_le_one_right (sqrt_nonneg a) h₂).trans h₁
  suffices √p * (1 - √a ^ 2) + √a * (1 - √p ^ 2) ≤ 1 - √a ^ 2 * √p ^ 2 by
    rwa [sq_sqrt ha, sq_sqrt hp] at this
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    (sub_nonneg.mpr h₃)]

private lemma product_bound {ι : Type} [DecidableEq ι] (f : ι → ℝ) (c : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (s : Finset ι) :
    ∑ i ∈ s, √(c * ∏ j ∈ s.erase i, f j) * (1 - f i) ≤ 1 - c * ∏ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simpa using sub_nonneg.mpr hc'
  | @insert a s ha ih =>
    have hp : 0 ≤ c * ∏ j ∈ s, f j := mul_nonneg hc (prod_nonneg fun j _ => hf j)
    have hp' : c * ∏ j ∈ s, f j ≤ 1 :=
      (mul_le_of_le_one_right hc (prod_le_one (fun j _ => hf j) (fun j _ => hf' j))).trans hc'
    rw [sum_insert ha, erase_insert ha, prod_insert ha, mul_left_comm c (f a)]
    apply le_trans _ (combine_factors (hf a) (hf' a) hp hp')
    apply add_le_add le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sqrt_nonneg (f a)))
    rw [Finset.mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun i hi => ?_
    have hai : a ≠ i := by rintro rfl; exact ha hi
    have hae : a ∉ s.erase i := fun h => ha (mem_of_mem_erase h)
    rw [erase_insert_of_ne hai, prod_insert hae, mul_left_comm c (f a),
      Real.sqrt_mul (hf a), mul_assoc]

private lemma factor_bounds (l : Label) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ l.factor x ∧ l.factor x < 1 ∧ 1 / (x + 1) ≤ 1 - l.factor x := by
  have hx' : 0 < x + 1 := by linarith
  cases l <;> simp only [Label.factor] <;> refine ⟨by positivity, ?_, ?_⟩
  all_goals field_simp; linarith

private lemma factor_derivative (l : Label) {x : ℝ} (hx : 1 ≤ x) :
    ∃ a : ℝ, HasDerivAt l.factor a x ∧ |a| = (1 / (x + 1)) ^ 2 := by
  have hx' : x + 1 ≠ 0 := by linarith
  have h := (hasDerivAt_id' x).add_const (1 : ℝ)
  cases l with
  | EQ =>
    refine ⟨_, (hasDerivAt_const x (1 : ℝ)).fun_div h hx', ?_⟩
    simp [abs_div, abs_of_nonneg (sq_nonneg (x + 1))]
  | NEQ =>
    refine ⟨_, (hasDerivAt_id' x).fun_div h hx', ?_⟩
    simp [abs_of_nonneg (sq_nonneg (x + 1))]

private lemma partial_formula (d : Descriptor) (y : Fin d.n → ℝ) (hy : ∀ j, 1 ≤ y j)
    (hQ : 0 < 1 - d.Q y) (i : Fin d.n) :
    √|d.partialDeriv y i| =
      √((1 / 2 : ℝ) ^ d.t * ∏ j ∈ univ.erase i, (d.label j).factor (y j)) *
        (1 / (y i + 1)) / (1 - d.Q y) := by
  let k := (1 / 2 : ℝ) ^ d.t * ∏ j ∈ univ.erase i, (d.label j).factor (y j)
  have hk : 0 ≤ k :=
    mul_nonneg (by positivity) (prod_nonneg fun j _ => (factor_bounds (d.label j) (hy j)).1)
  have he : (fun z => d.Q (Function.update y i z)) = fun z => k * (d.label i).factor z := by
    funext z
    unfold Descriptor.Q k
    rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self, mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  obtain ⟨a, ha, habs⟩ := factor_derivative (d.label i) (hy i)
  have hq : HasDerivAt (fun z => d.Q (Function.update y i z)) (k * a) (y i) := by
    rw [he]
    exact ha.const_mul k
  have hval := (hasDerivAt_const (y i) (1 : ℝ)).fun_div (hq.const_sub 1)
    (by simpa only [Function.update_eq_self] using hQ.ne')
  simp only [Function.update_eq_self, zero_mul, one_mul, zero_sub, neg_neg] at hval
  have hpos : 0 ≤ 1 / (y i + 1) := by have := hy i; positivity
  unfold Descriptor.partialDeriv Descriptor.value
  rw [hval.deriv, abs_div, abs_pow, abs_of_pos hQ, Real.sqrt_div (abs_nonneg _),
    Real.sqrt_sq hQ.le, abs_mul, abs_of_nonneg hk, habs, Real.sqrt_mul hk, Real.sqrt_sq hpos]

theorem solution (d : Descriptor) (hd : d.Nonsingular) (y : Fin d.n → ℝ) (hy : ∀ j, 1 ≤ y j) :
    ∑ i, Real.sqrt |d.partialDeriv y i| ≤ 1 := by
  let f := fun i => (d.label i).factor (y i)
  let c := (1 / 2 : ℝ) ^ d.t
  have hf : ∀ i, 0 ≤ f i := fun i => (factor_bounds (d.label i) (hy i)).1
  have hlt : ∀ i, f i < 1 := fun i => (factor_bounds (d.label i) (hy i)).2.1
  have hf' : ∀ i, f i ≤ 1 := fun i => (hlt i).le
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hQ : 0 < 1 - d.Q y := by
    apply sub_pos.mpr
    change c * (∏ i, f i) < 1
    rcases hd with ht | hn
    · exact lt_of_le_of_lt
        (mul_le_of_le_one_right hc (prod_le_one (fun i _ => hf i) (fun i _ => hf' i)))
        (pow_lt_one₀ (by norm_num) (by norm_num) ht)
    · let i : Fin d.n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hp := prod_anti_set_of_le_one hf hf' (subset_univ ({i} : Finset (Fin d.n)))
      simp only [prod_singleton] at hp
      exact lt_of_le_of_lt (mul_le_of_le_one_left (prod_nonneg fun j _ => hf j) hc')
        (hp.trans_lt (hlt i))
  calc
    _ ≤ ∑ i, √(c * ∏ j ∈ univ.erase i, f j) * (1 - f i) / (1 - d.Q y) := by
      refine sum_le_sum fun i _ => ?_
      rw [partial_formula d y hy hQ i]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (factor_bounds (d.label i) (hy i)).2.2 (sqrt_nonneg _)) hQ.le
    _ ≤ 1 := by
      rw [← Finset.sum_div, div_le_iff₀ hQ, one_mul]
      exact product_bound f c hf hf' hc hc' univ
