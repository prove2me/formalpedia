-- Prove2me | solution 1 for Xiang2026Coherence.equality_condition
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T19:08:53.777139+00:00
-- url     : https://prove2.me/submissions/a0bceb63-ef5f-4df8-b7c8-fe604eac49d8

import Mathlib
import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Xiang2026Coherence

/-! ## Sums over the Boolean cube -/

theorem sum_prod_bool {n : ℕ} (f : Fin n → Bool → ℝ) :
    ∑ a : Outcome n, ∏ i, f i (a i) = ∏ i, (f i false + f i true) := by
  rw [← Fintype.prod_sum]
  simp [add_comm]

theorem neg_one_pow_weight {n : ℕ} (a : Outcome n) :
    (-1 : ℝ) ^ weight a = ∏ i, if a i then -1 else 1 := by
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, weight]

theorem signed_sum_prod {n : ℕ} (f : Fin n → Bool → ℝ) :
    ∑ a : Outcome n, (-1 : ℝ) ^ weight a * ∏ i, f i (a i) = ∏ i, (f i false - f i true) := by
  have h : ∀ a : Outcome n, (-1 : ℝ) ^ weight a * ∏ i, f i (a i) =
      ∏ i, (if a i then -f i true else f i false) := by
    intro a
    rw [neg_one_pow_weight, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases a i <;> simp
  simp_rw [h]
  rw [sum_prod_bool (fun i b => if b then -f i true else f i false)]
  simp [sub_eq_add_neg]

theorem parity_sum (n : ℕ) (x : Fin n → ℝ) :
    ∑ a : Outcome n, (-1 : ℝ) ^ weight a * prodDist x a = ∏ i, (2 * x i - 1) := by
  unfold prodDist
  rw [signed_sum_prod (fun i b => if b then 1 - x i else x i)]
  refine prod_congr rfl fun i _ => ?_
  simp; ring

theorem neg_one_pow_weight_eq {n : ℕ} (a : Outcome n) :
    (-1 : ℝ) ^ weight a = if Even (weight a) then 1 else -1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_even_iff_odd.mp h).neg_one_pow

theorem pair_sum {n : ℕ} (P : Outcome n → Prop) [DecidablePred P] (p : Outcome n → ℝ) :
    ∑ A : Outcome n, ∑ A' : Outcome n, (if P A ∧ P A' ∧ A' ≠ A then p A * p A' else 0) =
      (∑ A, if P A then p A else 0) ^ 2 - ∑ A, if P A then p A ^ 2 else 0 := by
  have h : ∀ A A' : Outcome n, (if P A ∧ P A' ∧ A' ≠ A then p A * p A' else 0) =
      (if P A then p A else 0) * (if P A' then p A' else 0) -
        (if A' = A then (if P A then p A ^ 2 else 0) else 0) := by
    intro A A'
    by_cases hA : P A <;> by_cases hA' : P A' <;> by_cases he : A' = A <;> simp_all; ring
  simp_rw [h, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← sum_mul_sum]
  ring

theorem eq_8 (n : ℕ) (p : Outcome n → ℝ) (hp : ∑ a, p a = 1) :
    C n p = (1 / 2) * |∑ a, (-1 : ℝ) ^ weight a * p a - ∑ a, (-1 : ℝ) ^ weight a * p a ^ 2| := by
  unfold C
  rw [pair_sum (fun A => Even (weight A)) p, pair_sum (fun A => ¬ Even (weight A)) p]
  set E := ∑ A : Outcome n, if Even (weight A) then p A else 0
  set O := ∑ A : Outcome n, if ¬ Even (weight A) then p A else 0
  have hEO : E + O = 1 := by
    rw [← hp, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have h1 : ∑ a, (-1 : ℝ) ^ weight a * p a = E - O := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [neg_one_pow_weight_eq]; split_ifs <;> simp
  have h2 : ∑ a, (-1 : ℝ) ^ weight a * p a ^ 2 =
      (∑ A : Outcome n, if Even (weight A) then p A ^ 2 else 0) -
        ∑ A : Outcome n, if ¬ Even (weight A) then p A ^ 2 else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [neg_one_pow_weight_eq]; split_ifs <;> simp
  rw [h1, h2]
  congr 2
  have : E ^ 2 - O ^ 2 = E - O := by
    rw [sq_sub_sq, hEO, one_mul]
  linarith

/-! ## Lemma 5 and identity (11) -/

theorem sum_prodDist {n : ℕ} (x : Fin n → ℝ) : ∑ a : Outcome n, prodDist x a = 1 := by
  unfold prodDist
  rw [sum_prod_bool (fun i b => if b then 1 - x i else x i)]
  simp

theorem signed_sum_prodDist_mul {n : ℕ} (x y : Fin n → ℝ) :
    ∑ a : Outcome n, (-1 : ℝ) ^ weight a * (prodDist x a * prodDist y a) =
      ∏ i, ((2 * x i - 1) + (2 * y i - 1)) / 2 := by
  unfold prodDist
  simp_rw [← prod_mul_distrib]
  rw [signed_sum_prod (fun i b => (if b then 1 - x i else x i) * (if b then 1 - y i else y i))]
  refine prod_congr rfl fun i _ => ?_
  simp; ring

theorem lemma_5 (n m : ℕ) (γ : Fin m → ℝ) (hγ : ∑ j, γ j = 1) (x : Fin m → Fin n → ℝ) :
    C n (mixDist γ x) = (1 / 2) * |∑ j, ∑ k, γ j * γ k *
      (Pbr (fun j i => 2 * x j i - 1) j - Mbr (fun j i => 2 * x j i - 1) j k)| := by
  have hsum : ∑ a, mixDist γ x a = 1 := by
    unfold mixDist
    rw [sum_comm]
    simp_rw [← mul_sum, sum_prodDist, mul_one, hγ]
  rw [eq_8 n _ hsum]
  have h1 : ∑ a, (-1 : ℝ) ^ weight a * mixDist γ x a =
      ∑ j, ∑ k, γ j * γ k * Pbr (fun j i => 2 * x j i - 1) j := by
    unfold mixDist
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← mul_sum, hγ, mul_one, Pbr, ← parity_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    ring
  have h2 : ∑ a, (-1 : ℝ) ^ weight a * mixDist γ x a ^ 2 =
      ∑ j, ∑ k, γ j * γ k * Mbr (fun j i => 2 * x j i - 1) j k := by
    unfold mixDist
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Mbr, ← signed_sum_prodDist_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [h1, h2, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]

theorem Mbr_self {n m : ℕ} (r : Fin m → Fin n → ℝ) (j : Fin m) : Mbr r j j = Pbr r j := by
  unfold Mbr Pbr
  refine prod_congr rfl fun i _ => ?_
  ring

theorem eq_11 (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Fin n → ℝ) :
    C n (twoBranch γ x y) =
      γ * (1 - γ) / 2 * |gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1)| := by
  have ht : twoBranch γ x y = mixDist ![γ, 1 - γ] ![x, y] := by
    funext a
    simp [twoBranch, mixDist, Fin.sum_univ_two]
  rw [ht, lemma_5 n 2 _ (by simp [Fin.sum_univ_two]) _]
  simp only [Fin.sum_univ_two, Mbr_self, sub_self, mul_zero, zero_add, add_zero]
  have hM : Mbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 1 0 =
      Mbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 1 := by
    unfold Mbr
    refine prod_congr rfl fun i _ => ?_
    ring
  rw [hM]
  have hg : gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1) =
      Pbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 +
        Pbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 1 -
          2 * Mbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 1 := by
    simp [gfun, Pbr, Mbr]
  rw [hg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show γ * (1 - γ) * (Pbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 -
        Mbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 1) +
      (1 - γ) * γ * (Pbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 1 -
        Mbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 1) =
      (γ * (1 - γ)) * (Pbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 +
        Pbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 1 -
          2 * Mbr (fun j i => 2 * (![x, y] : Fin 2 → Fin n → ℝ) j i - 1) 0 1) by ring]
  rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ γ * (1 - γ))]
  ring

/-! ## Lemma 1, Lemma 2, Theorem 3 -/

theorem lemma_1_aux {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℝ) → ℝ)
    (hh : IsMultiaffine h) (S : Finset ι) :
    ∀ x : ι → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) → (∀ i, i ∉ S → x i = 1 ∨ x i = -1) →
      ∃ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) ∧ h x ≤ h v := by
  induction S using Finset.induction_on with
  | empty => exact fun x _ hS => ⟨x, fun i => hS i (Finset.notMem_empty i), le_rfl⟩
  | insert i S hiS ih =>
    intro x hx hS
    obtain ⟨c, d, hcd⟩ := hh x i
    set t0 : ℝ := if 0 ≤ d then 1 else -1 with ht0
    have hle : h x ≤ h (Function.update x i t0) := by
      have e1 := hcd (x i)
      rw [Function.update_eq_self] at e1
      rw [e1, hcd t0]
      have := hx i
      by_cases hd : 0 ≤ d
      · simp only [ht0, if_pos hd]; nlinarith
      · simp only [ht0, if_neg hd]; push Not at hd; nlinarith
    obtain ⟨v, hv, hv'⟩ := ih (Function.update x i t0)
      (fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, ht0]; split_ifs <;> norm_num
        · rw [Function.update_of_ne hj]; exact hx j)
      (fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self, ht0]; split_ifs <;> simp
        · rw [Function.update_of_ne hji]; exact hS j (by simp [hji, hj]))
    exact ⟨v, hv, hle.trans hv'⟩

theorem lemma_1 {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℝ) → ℝ)
    (hh : IsMultiaffine h) (x : ι → ℝ) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    (∃ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) ∧ h x ≤ h v) ∧
      (∃ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) ∧ h v ≤ h x) := by
  refine ⟨lemma_1_aux h hh univ x hx (fun i hi => absurd (mem_univ i) hi), ?_⟩
  have hh' : IsMultiaffine (fun z => -h z) := by
    intro z i
    obtain ⟨c, d, hcd⟩ := hh z i
    exact ⟨-c, -d, fun t => by simp only [hcd]; ring⟩
  obtain ⟨v, hv, hv'⟩ := lemma_1_aux _ hh' univ x hx (fun i hi => absurd (mem_univ i) hi)
  exact ⟨v, hv, by linarith⟩

theorem prod_update_affine {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∃ e : ℝ, ∀ t : ℝ, ∏ j, Function.update f i t j = t * e :=
  ⟨∏ j ∈ univ \ {i}, f j, fun t => prod_update_of_mem (mem_univ i) f t⟩

theorem gfun_vertex {n : ℕ} (r s : Fin n → ℝ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : |gfun r s| ≤ 2 := by
  have habs : ∀ v : Fin n → ℝ, (∀ i, v i = 1 ∨ v i = -1) → |∏ i, v i| = 1 := by
    intro v hv
    rw [abs_prod]
    exact prod_eq_one fun i _ => by rcases hv i with h | h <;> simp [h]
  by_cases hrs : ∀ i, r i = s i
  · have : gfun r s = 0 := by
      unfold gfun
      have e1 : (fun i => (r i + s i) / 2) = r := funext fun i => by rw [hrs i]; ring
      have e2 : r = s := funext hrs
      rw [e1, e2]; ring
    rw [this]; norm_num
  · push Not at hrs
    obtain ⟨i, hi⟩ := hrs
    have hz : ∏ j, (r j + s j) / 2 = 0 := by
      apply prod_eq_zero (mem_univ i)
      rcases hr i with h1 | h1 <;> rcases hs i with h2 | h2 <;> simp_all
    unfold gfun
    rw [hz, mul_zero, sub_zero]
    calc |∏ i, r i + ∏ i, s i| ≤ |∏ i, r i| + |∏ i, s i| := abs_add_le _ _
      _ = 2 := by rw [habs r hr, habs s hs]; norm_num

/-- `g` as a function of the `2n` variables `(r, s)`. -/
noncomputable def gsum {n : ℕ} (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  gfun (fun i => z (Sum.inl i)) (fun i => z (Sum.inr i))

theorem gsum_multiaffine (n : ℕ) : IsMultiaffine (@gsum n) := by
  intro z k
  rcases k with i | i
  · obtain ⟨e1, he1⟩ := prod_update_affine (fun j => z (Sum.inl j)) i
    obtain ⟨e2, he2⟩ := prod_update_affine (fun j => (z (Sum.inl j) + z (Sum.inr j)) / 2) i
    refine ⟨∏ j, z (Sum.inr j) - 2 * (z (Sum.inr i) / 2 * e2), e1 - e2, fun t => ?_⟩
    have a1 : (fun j => Function.update z (Sum.inl i) t (Sum.inl j)) =
        Function.update (fun j => z (Sum.inl j)) i t := by
      funext j; by_cases hj : j = i <;> simp [hj]
    have a2 : (fun j => Function.update z (Sum.inl i) t (Sum.inr j)) = fun j => z (Sum.inr j) := by
      funext j; simp
    have a3 : (fun j => (Function.update z (Sum.inl i) t (Sum.inl j) +
        Function.update z (Sum.inl i) t (Sum.inr j)) / 2) =
        Function.update (fun j => (z (Sum.inl j) + z (Sum.inr j)) / 2) i ((t + z (Sum.inr i)) / 2) := by
      funext j; by_cases hj : j = i <;> simp [hj]
    unfold gsum gfun
    rw [a3, he2, a2, a1, he1]
    ring
  · obtain ⟨e1, he1⟩ := prod_update_affine (fun j => z (Sum.inr j)) i
    obtain ⟨e2, he2⟩ := prod_update_affine (fun j => (z (Sum.inl j) + z (Sum.inr j)) / 2) i
    refine ⟨∏ j, z (Sum.inl j) - 2 * (z (Sum.inl i) / 2 * e2), e1 - e2, fun t => ?_⟩
    have a1 : (fun j => Function.update z (Sum.inr i) t (Sum.inr j)) =
        Function.update (fun j => z (Sum.inr j)) i t := by
      funext j; by_cases hj : j = i <;> simp [hj]
    have a2 : (fun j => Function.update z (Sum.inr i) t (Sum.inl j)) = fun j => z (Sum.inl j) := by
      funext j; simp
    have a3 : (fun j => (Function.update z (Sum.inr i) t (Sum.inl j) +
        Function.update z (Sum.inr i) t (Sum.inr j)) / 2) =
        Function.update (fun j => (z (Sum.inl j) + z (Sum.inr j)) / 2) i ((z (Sum.inl i) + t) / 2) := by
      funext j; by_cases hj : j = i <;> simp [hj]
    unfold gsum gfun
    rw [a3, he2, a2, a1, he1]
    ring

theorem lemma_2 (n : ℕ) (r s : Fin n → ℝ) (hr : ∀ i, -1 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) : |gfun r s| ≤ 2 := by
  set z : Fin n ⊕ Fin n → ℝ := Sum.elim r s with hz
  have hzb : ∀ k, -1 ≤ z k ∧ z k ≤ 1 := by
    intro k; rcases k with i | i
    · exact hr i
    · exact hs i
  have hg : gfun r s = gsum z := rfl
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := lemma_1 _ (gsum_multiaffine n) z hzb
  have b1 := gfun_vertex (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i))
    (fun i => hv _) (fun i => hv _)
  have b2 := gfun_vertex (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i))
    (fun i => hw _) (fun i => hw _)
  change |gsum v| ≤ 2 at b1
  change |gsum w| ≤ 2 at b2
  rw [hg, abs_le]
  constructor
  · linarith [(abs_le.mp b2).1]
  · linarith [(abs_le.mp b1).2]

theorem bias_bound {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ i, -1 ≤ 2 * x i - 1 ∧ 2 * x i - 1 ≤ 1 :=
  fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem theorem_3 (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    C n (twoBranch γ x y) ≤ 1 / 4 := by
  rw [eq_11 n γ hγ0 hγ1]
  have hg := lemma_2 n _ _ (bias_bound x hx) (bias_bound y hy)
  have h0 : 0 ≤ γ * (1 - γ) := by nlinarith
  have h1 : γ * (1 - γ) ≤ 1 / 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
  have := abs_nonneg (gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1))
  nlinarith

/-! ## Tightness, equality condition, even outcomes, quantum value -/

theorem theorem_3_tight (n : ℕ) (hn : 2 ≤ n) :
    ∃ (γ : ℝ) (x y : Fin n → ℝ), 0 ≤ γ ∧ γ ≤ 1 ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ C n (twoBranch γ x y) = 1 / 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨1 / 2, fun _ => 1, fun i => if i.val < 2 then 0 else 1, by norm_num, by norm_num,
    fun _ => by norm_num, fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [eq_11 _ _ (by norm_num) (by norm_num)]
  have hg : gfun (fun _ : Fin (k + 2) => 2 * (1 : ℝ) - 1)
      (fun i : Fin (k + 2) => 2 * (if i.val < 2 then (0 : ℝ) else 1) - 1) = 2 := by
    have p1 : ∏ i : Fin (k + 2), (2 * (if i.val < 2 then (0 : ℝ) else 1) - 1) = 1 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp; norm_num
    have p2 : ∏ i : Fin (k + 2), ((2 * (1 : ℝ) - 1) +
        (2 * (if i.val < 2 then (0 : ℝ) else 1) - 1)) / 2 = 0 := by
      rw [Fin.prod_univ_succ]
      simp; norm_num
    unfold gfun
    rw [p1, p2]
    simp; norm_num
  rw [hg]; norm_num

theorem equality_condition_arch (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    C n (twoBranch γ x y) = 1 / 4 ↔
      γ = 1 / 2 ∧ |gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1)| = 2 := by
  rw [eq_11 n γ hγ0 hγ1]
  have hg := lemma_2 n _ _ (bias_bound x hx) (bias_bound y hy)
  set G := |gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1)|
  have hG0 : 0 ≤ G := abs_nonneg _
  constructor
  · intro h
    have h1 : γ * (1 - γ) ≤ 1 / 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
    have h0 : 0 ≤ γ * (1 - γ) := by nlinarith
    have hG : G = 2 := by nlinarith
    refine ⟨?_, hG⟩
    rw [hG] at h
    nlinarith [sq_nonneg (γ - 1 / 2)]
  · rintro ⟨rfl, hG⟩
    rw [hG]; norm_num

theorem card_even_real (n : ℕ) (hn : 1 ≤ n) :
    ∑ a : Outcome n, (if Even (weight a) then (1 : ℝ) else 0) = 2 ^ (n - 1) := by
  have h1 : ∑ a : Outcome n, (-1 : ℝ) ^ weight a = 0 := by
    have := signed_sum_prod (n := n) (fun _ _ => 1)
    simp only [prod_const_one, mul_one, sub_self] at this
    rw [this, prod_const, card_univ, Fintype.card_fin, zero_pow (by omega)]
  have h2 : ∑ a : Outcome n, (1 : ℝ) = 2 ^ n := by simp
  have h3 : ∑ a : Outcome n, (-1 : ℝ) ^ weight a + ∑ a : Outcome n, (1 : ℝ) =
      2 * ∑ a : Outcome n, (if Even (weight a) then (1 : ℝ) else 0) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [neg_one_pow_weight_eq]; split_ifs <;> norm_num
  rw [h1, h2, zero_add] at h3
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ] at *
  linarith

theorem card_odd_real (n : ℕ) (hn : 1 ≤ n) :
    ∑ a : Outcome n, (if ¬ Even (weight a) then (1 : ℝ) else 0) = 2 ^ (n - 1) := by
  have h := card_even_real n hn
  have h2 : ∑ a : Outcome n, ((if Even (weight a) then (1 : ℝ) else 0) +
      (if ¬ Even (weight a) then (1 : ℝ) else 0)) = 2 ^ n := by
    rw [show (2 : ℝ) ^ n = ∑ a : Outcome n, (1 : ℝ) by simp]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp_all
  rw [sum_add_distrib, h] at h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  rw [pow_succ] at h2
  linarith

theorem quantum_value (n : ℕ) (hn : 1 ≤ n) : C n (quantumDist n) = 1 / 2 - (1 / 2) ^ n := by
  have hc := card_even_real n hn
  have hq : ∀ a, quantumDist n a = (1 / 2 : ℝ) ^ (n - 1) *
      (if Even (weight a) then (1 : ℝ) else 0) := by
    intro a; unfold quantumDist; split_ifs <;> simp
  have hsum : ∑ a, quantumDist n a = 1 := by
    simp_rw [hq, ← mul_sum, hc, ← mul_pow]; norm_num
  rw [eq_8 n _ hsum]
  have e1 : ∑ a, (-1 : ℝ) ^ weight a * quantumDist n a = 1 := by
    refine Eq.trans (sum_congr rfl fun a _ => ?_) hsum
    rw [hq, neg_one_pow_weight_eq]; split_ifs <;> simp
  have e2 : ∑ a, (-1 : ℝ) ^ weight a * quantumDist n a ^ 2 = (1 / 2) ^ (n - 1) := by
    have : ∀ a, (-1 : ℝ) ^ weight a * quantumDist n a ^ 2 =
        ((1 / 2 : ℝ) ^ (n - 1)) ^ 2 * (if Even (weight a) then (1 : ℝ) else 0) := by
      intro a; rw [hq, neg_one_pow_weight_eq]; split_ifs <;> simp
    simp_rw [this, ← mul_sum, hc]
    rw [sq, mul_assoc, ← mul_pow]; norm_num
  rw [e1, e2]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have h0 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_of_nonneg (by linarith)]
  ring

theorem quantum_gap (n : ℕ) (hn : 3 ≤ n) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    C n (twoBranch γ x y) < C n (quantumDist n) := by
  rw [quantum_value n (by omega)]
  have h := theorem_3 n γ hγ0 hγ1 x y hx hy
  have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]

/-! ## The ceiling for every distribution, Corollary 8, attainment -/

theorem half_bound {n : ℕ} (P : Outcome n → Prop) [DecidablePred P] (p : Outcome n → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (K : ℝ) (hK : 1 ≤ K)
    (hc : ((univ.filter P).card : ℝ) ≤ K) :
    0 ≤ ∑ A : Outcome n, ∑ A' : Outcome n, (if P A ∧ P A' ∧ A' ≠ A then p A * p A' else 0) ∧
    ∑ A : Outcome n, ∑ A' : Outcome n, (if P A ∧ P A' ∧ A' ≠ A then p A * p A' else 0) ≤
      1 - 1 / K := by
  constructor
  · refine sum_nonneg fun A _ => sum_nonneg fun A' _ => ?_
    split_ifs
    · exact mul_nonneg (hp0 A) (hp0 A')
    · exact le_refl 0
  rw [pair_sum]
  set E := ∑ A, if P A then p A else 0
  set D := ∑ A, if P A then p A ^ 2 else 0
  have hE : E = ∑ A ∈ univ.filter P, p A := by rw [sum_filter]
  have hD : D = ∑ A ∈ univ.filter P, p A ^ 2 := by rw [sum_filter]
  have hcs : E ^ 2 ≤ ((univ.filter P).card : ℝ) * D := by
    rw [hE, hD]; exact sq_sum_le_card_mul_sum_sq
  have hE0 : 0 ≤ E := sum_nonneg fun A _ => by split_ifs; exacts [hp0 A, le_refl 0]
  have hE1 : E ≤ 1 := by
    rw [← hp]; exact sum_le_sum fun A _ => by split_ifs; exacts [le_refl _, hp0 A]
  have hD0 : 0 ≤ D := sum_nonneg fun A _ => by split_ifs; exacts [sq_nonneg _, le_refl 0]
  have hK0 : 0 < K := by linarith
  have h1 : E ^ 2 ≤ K * D := hcs.trans (mul_le_mul_of_nonneg_right hc hD0)
  have h2 : E ^ 2 / K ≤ D := by rw [div_le_iff₀ hK0]; linarith
  have h3 : E ^ 2 - D ≤ E ^ 2 * (1 - 1 / K) := by
    have : E ^ 2 * (1 - 1 / K) = E ^ 2 - E ^ 2 / K := by ring
    linarith
  have h4 : E ^ 2 ≤ 1 := by nlinarith
  have h5 : 0 ≤ 1 - 1 / K := by
    rw [sub_nonneg, div_le_one hK0]; exact hK
  nlinarith

theorem card_filter_even (n : ℕ) (hn : 1 ≤ n) :
    ((univ.filter fun a : Outcome n => Even (weight a)).card : ℝ) = 2 ^ (n - 1) := by
  rw [← card_even_real n hn, ← sum_boole]

theorem card_filter_odd (n : ℕ) (hn : 1 ≤ n) :
    ((univ.filter fun a : Outcome n => ¬ Even (weight a)).card : ℝ) = 2 ^ (n - 1) := by
  rw [← card_odd_real n hn, ← sum_boole]

theorem witness_le_of_prob (n : ℕ) (hn : 1 ≤ n) (p : Outcome n → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp : ∑ a, p a = 1) : C n p ≤ (1 / 2) * (1 - 1 / 2 ^ (n - 1)) := by
  have hK : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
  obtain ⟨e0, e1⟩ := half_bound (fun a => Even (weight a)) p hp0 hp _ hK
    (card_filter_even n hn).le
  obtain ⟨o0, o1⟩ := half_bound (fun a => ¬ Even (weight a)) p hp0 hp _ hK
    (card_filter_odd n hn).le
  unfold C
  have : |(∑ A : Outcome n, ∑ A' : Outcome n,
      if Even (weight A) ∧ Even (weight A') ∧ A' ≠ A then p A * p A' else 0) -
    (∑ B : Outcome n, ∑ B' : Outcome n,
      if ¬ Even (weight B) ∧ ¬ Even (weight B') ∧ B' ≠ B then p B * p B' else 0)| ≤
      1 - 1 / 2 ^ (n - 1) := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- The deterministic local distribution that outputs `b i` at party `i`. -/
def vert {n : ℕ} (b : Outcome n) : Fin n → ℝ := fun i => if b i then 0 else 1

theorem prodDist_vert {n : ℕ} (b a : Outcome n) :
    prodDist (vert b) a = if a = b then 1 else 0 := by
  unfold prodDist vert
  split_ifs with h
  · subst h
    exact prod_eq_one fun i _ => by cases a i <;> simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    apply prod_eq_zero (mem_univ i)
    cases ha : a i <;> cases hb : b i <;> simp_all

theorem C_uniform (n k : ℕ) (hk : 1 ≤ k) (f : Fin k → Outcome n) (hf : Function.Injective f)
    (he : ∀ j, Even (weight (f j))) :
    C n (fun a => ∑ j, (1 / k : ℝ) * (if a = f j then 1 else 0)) = (1 / 2) * (1 - 1 / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∑ a, (fun a => ∑ j, (1 / k : ℝ) * (if a = f j then 1 else 0)) a = 1 := by
    simp only
    rw [sum_comm]
    simp [hk0.ne']
  rw [eq_8 n _ hsum]
  have e1 : ∑ a, (-1 : ℝ) ^ weight a * ∑ j, (1 / k : ℝ) * (if a = f j then 1 else 0) = 1 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ j : Fin k, ∑ a : Outcome n, (-1 : ℝ) ^ weight a * ((1 / k : ℝ) *
        (if a = f j then 1 else 0)) = 1 / k := by
      intro j
      rw [sum_eq_single (f j) (fun b _ hb => by simp [hb]) (by simp)]
      simp [(he j).neg_one_pow]
    simp_rw [this]
    simp [hk0.ne']
  have e2 : ∑ a, (-1 : ℝ) ^ weight a * (∑ j, (1 / k : ℝ) * (if a = f j then 1 else 0)) ^ 2 =
      1 / k := by
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [sum_comm]
    have : ∀ j : Fin k, ∑ a : Outcome n, ∑ l : Fin k, (-1 : ℝ) ^ weight a *
        ((1 / k : ℝ) * (if a = f j then 1 else 0) * ((1 / k : ℝ) * (if a = f l then 1 else 0))) =
        1 / k ^ 2 := by
      intro j
      rw [sum_eq_single (f j) (fun b _ hb => by simp [hb]) (by simp)]
      rw [sum_eq_single j (fun l _ hl => by simp [hf.ne (Ne.symm hl)]) (by simp)]
      simp [(he j).neg_one_pow]; ring
    simp_rw [this]
    simp; field_simp
  rw [e1, e2, abs_of_nonneg]
  rw [sub_nonneg, div_le_one hk0]; exact_mod_cast hk

theorem even_equiv (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({a : Outcome n // Even (weight a)} ≃ Fin (2 ^ (n - 1))) := by
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  rw [Fintype.card_subtype]
  exact_mod_cast card_filter_even n hn

theorem corollary_8 (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : Fin (2 ^ (n - 1)) → Outcome n, Function.Injective e ∧ (∀ j, Even (weight (e j))) ∧
      quantumDist n = mixDist (fun _ => (1 / 2 : ℝ) ^ (n - 1))
        (fun j i => if e j i then 0 else 1) := by
  obtain ⟨E⟩ := even_equiv n hn
  refine ⟨fun j => (E.symm j).val, fun j l h => E.symm.injective (Subtype.ext h),
    fun j => (E.symm j).prop, ?_⟩
  funext a
  unfold mixDist
  have hv : ∀ j, (fun i => if (E.symm j).val i then (0 : ℝ) else 1) = vert (E.symm j).val :=
    fun j => rfl
  simp_rw [hv, prodDist_vert, ← mul_sum]
  rw [Equiv.sum_comp E.symm (fun b => if a = b.val then (1 : ℝ) else 0)]
  unfold quantumDist
  split_ifs with ha
  · rw [Fintype.sum_eq_single ⟨a, ha⟩ (fun b hb => by
      rw [if_neg]; intro h; exact hb (Subtype.ext h.symm))]
    simp
  · rw [sum_eq_zero fun b _ => by rw [if_neg]; intro h; exact ha (h ▸ b.prop)]
    simp

/-! ## Theorem 6 -/

/-- A real function of one real variable that is affine. -/
def AffineFun (f : ℝ → ℝ) : Prop := ∃ c d : ℝ, ∀ t, f t = c + d * t

theorem affineFun_sum {α : Type} (s : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ a ∈ s, AffineFun (f a)) : AffineFun (fun t => ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun t => by simp⟩
  | insert a s ha ih =>
    obtain ⟨c1, d1, h1⟩ := h a (mem_insert_self a s)
    obtain ⟨c2, d2, h2⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    exact ⟨c1 + c2, d1 + d2, fun t => by
      have := h2 t; simp only at this ⊢; rw [sum_insert ha, h1, this]; ring⟩

theorem affineFun_prod {n : ℕ} (g : Fin n → ℝ → ℝ) (i0 : Fin n)
    (hc : ∀ i, i ≠ i0 → ∀ t, g i t = g i 0) (ha : AffineFun (g i0)) :
    AffineFun (fun t => ∏ i, g i t) := by
  obtain ⟨c, d, h⟩ := ha
  refine ⟨c * ∏ i ∈ univ.erase i0, g i 0, d * ∏ i ∈ univ.erase i0, g i 0, fun t => ?_⟩
  show ∏ i, g i t = _
  rw [← mul_prod_erase univ (fun i => g i t) (mem_univ i0), h,
    prod_congr rfl fun i hi => hc i (ne_of_mem_erase hi) t]
  ring

/-- The function `F` of the proof of Theorem 6, in the `mn` bias variables. -/
noncomputable def Ffun {n m : ℕ} (γ : Fin m → ℝ) (z : Fin m × Fin n → ℝ) : ℝ :=
  ∑ j, ∑ k, γ j * γ k * (Pbr (fun j i => z (j, i)) j - Mbr (fun j i => z (j, i)) j k)

theorem Ffun_multiaffine {n m : ℕ} (γ : Fin m → ℝ) : IsMultiaffine (@Ffun n m γ) := by
  intro z ⟨j0, i0⟩
  have hu : ∀ (j : Fin m) (i : Fin n) (t : ℝ), Function.update z (j0, i0) t (j, i) =
      if j = j0 ∧ i = i0 then t else z (j, i) := by
    intro j i t
    by_cases h : j = j0 ∧ i = i0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [if_neg h, Function.update_of_ne]
      intro he; apply h; simp only [Prod.mk.injEq] at he; exact he
  have key : AffineFun (fun t => Ffun γ (Function.update z (j0, i0) t)) := by
    unfold Ffun Pbr Mbr
    simp_rw [hu]
    refine affineFun_sum _ _ fun j _ => affineFun_sum _ _ fun k _ => ?_
    have hP : AffineFun (fun t => ∏ i, if j = j0 ∧ i = i0 then t else z (j, i)) := by
      refine affineFun_prod _ i0 (fun i hi t => by simp [hi]) ?_
      by_cases hj : j = j0
      · exact ⟨0, 1, fun t => by simp [hj]⟩
      · exact ⟨z (j, i0), 0, fun t => by simp [hj]⟩
    have hM : AffineFun (fun t => ∏ i, ((if j = j0 ∧ i = i0 then t else z (j, i)) +
        (if k = j0 ∧ i = i0 then t else z (k, i))) / 2) := by
      refine affineFun_prod _ i0 (fun i hi t => by simp [hi]) ?_
      by_cases hj : j = j0 <;> by_cases hk : k = j0
      · exact ⟨0, 1, fun t => by simp [hj, hk]⟩
      · exact ⟨z (k, i0) / 2, 1 / 2, fun t => by simp [hj, hk]; ring⟩
      · exact ⟨z (j, i0) / 2, 1 / 2, fun t => by simp [hj, hk]; ring⟩
      · exact ⟨(z (j, i0) + z (k, i0)) / 2, 0, fun t => by simp [hj, hk]⟩
    obtain ⟨c1, d1, h1⟩ := hP
    obtain ⟨c2, d2, h2⟩ := hM
    exact ⟨γ j * γ k * (c1 - c2), γ j * γ k * (d1 - d2), fun t => by
      simp only at h1 h2 ⊢; rw [h1, h2]; ring⟩
  obtain ⟨c, d, h⟩ := key
  exact ⟨c, d, h⟩

theorem Ffun_vertex {n m : ℕ} (γ : Fin m → ℝ) (hγ0 : ∀ j, 0 ≤ γ j) (v : Fin m × Fin n → ℝ)
    (hv : ∀ q, v q = 1 ∨ v q = -1) :
    |Ffun γ v| ≤ ∑ j, ∑ k, γ j * γ k * (if j = k then 0 else 1) := by
  unfold Ffun
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hγ0 j) (hγ0 k))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hγ0 j) (hγ0 k))
  split_ifs with hjk
  · subst hjk; rw [Mbr_self, sub_self, abs_zero]
  · by_cases hrow : ∀ i, v (j, i) = v (k, i)
    · have : Mbr (fun j i => v (j, i)) j k = Pbr (fun j i => v (j, i)) j := by
        unfold Mbr Pbr
        exact prod_congr rfl fun i _ => by simp only; rw [hrow i]; ring
      rw [this, sub_self, abs_zero]; norm_num
    · push Not at hrow
      obtain ⟨i, hi⟩ := hrow
      have hM : Mbr (fun j i => v (j, i)) j k = 0 := by
        unfold Mbr
        apply prod_eq_zero (mem_univ i)
        rcases hv (j, i) with h1 | h1 <;> rcases hv (k, i) with h2 | h2 <;> simp_all
      rw [hM, sub_zero, Pbr, abs_prod]
      exact (prod_eq_one fun i _ => by rcases hv (j, i) with h | h <;> simp [h]).le

theorem offdiag_le {m : ℕ} (hm : 1 ≤ m) (γ : Fin m → ℝ) (hγ : ∑ j, γ j = 1) :
    ∑ j, ∑ k, γ j * γ k * (if j = k then 0 else 1) ≤ 1 - 1 / m := by
  have h1 : ∑ j, ∑ k, γ j * γ k * (if j = k then (0 : ℝ) else 1) =
      (∑ j, γ j) ^ 2 - ∑ j, γ j ^ 2 := by
    have e : ∀ j k : Fin m, γ j * γ k * (if j = k then (0 : ℝ) else 1) =
        γ j * γ k - (if j = k then γ j * γ k else 0) := by
      intro j k; split_ifs <;> ring
    simp_rw [e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    rw [sq, sum_mul_sum]
    simp [sq]
  have hcs : (∑ j, γ j) ^ 2 ≤ (univ.card : ℝ) * ∑ j, γ j ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [card_univ, Fintype.card_fin, hγ] at hcs
  rw [h1, hγ]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have : 1 / (m : ℝ) ≤ ∑ j, γ j ^ 2 := by rw [div_le_iff₀ hm0]; linarith
  linarith

theorem theorem_6_bound (n m : ℕ) (hm : 1 ≤ m) (γ : Fin m → ℝ) (hγ0 : ∀ j, 0 ≤ γ j)
    (hγ : ∑ j, γ j = 1) (x : Fin m → Fin n → ℝ) (hx : ∀ j i, 0 ≤ x j i ∧ x j i ≤ 1) :
    C n (mixDist γ x) ≤ (1 / 2) * (1 - 1 / m) := by
  rw [lemma_5 n m γ hγ x]
  set z : Fin m × Fin n → ℝ := fun q => 2 * x q.1 q.2 - 1
  have hz : ∀ q, -1 ≤ z q ∧ z q ≤ 1 :=
    fun q => ⟨by linarith [(hx q.1 q.2).1], by linarith [(hx q.1 q.2).2]⟩
  change (1 / 2) * |Ffun γ z| ≤ _
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := lemma_1 _ (Ffun_multiaffine (n := n) γ) z hz
  have b1 := (Ffun_vertex γ hγ0 v hv).trans (offdiag_le hm γ hγ)
  have b2 := (Ffun_vertex γ hγ0 w hw).trans (offdiag_le hm γ hγ)
  have : |Ffun γ z| ≤ 1 - 1 / m := by
    rw [abs_le]
    constructor
    · linarith [(abs_le.mp b2).1]
    · linarith [(abs_le.mp b1).2]
  linarith

theorem prodDist_nonneg {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (a : Outcome n) :
    0 ≤ prodDist x a :=
  prod_nonneg fun i _ => by split_ifs; exacts [by linarith [(hx i).2], (hx i).1]

theorem theorem_6_ceiling (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (γ : Fin m → ℝ)
    (hγ0 : ∀ j, 0 ≤ γ j) (hγ : ∑ j, γ j = 1) (x : Fin m → Fin n → ℝ)
    (hx : ∀ j i, 0 ≤ x j i ∧ x j i ≤ 1) :
    C n (mixDist γ x) ≤ (1 / 2) * (1 - 1 / (min m (2 ^ (n - 1)) : ℕ)) := by
  rcases le_total m (2 ^ (n - 1)) with h | h
  · rw [min_eq_left h]; exact theorem_6_bound n m hm γ hγ0 hγ x hx
  · rw [min_eq_right h]
    have hsum : ∑ a, mixDist γ x a = 1 := by
      unfold mixDist
      rw [sum_comm]
      simp_rw [← mul_sum, sum_prodDist, mul_one, hγ]
    have := witness_le_of_prob n hn (mixDist γ x)
      (fun a => sum_nonneg fun j _ => mul_nonneg (hγ0 j) (prodDist_nonneg _ (hx j) a)) hsum
    simpa using this

theorem theorem_6_attained (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (γ : Fin m → ℝ) (x : Fin m → Fin n → ℝ), (∀ j, 0 ≤ γ j) ∧ ∑ j, γ j = 1 ∧
      (∀ j i, 0 ≤ x j i ∧ x j i ≤ 1) ∧
      C n (mixDist γ x) = (1 / 2) * (1 - 1 / (min m (2 ^ (n - 1)) : ℕ)) := by
  set k := min m (2 ^ (n - 1)) with hk
  have hk1 : 1 ≤ k := le_min hm (Nat.one_le_two_pow)
  have hkm : k ≤ m := min_le_left _ _
  have hk2 : k ≤ 2 ^ (n - 1) := min_le_right _ _
  obtain ⟨E⟩ := even_equiv n hn
  set f : Fin k → Outcome n := fun j => (E.symm (Fin.castLE hk2 j)).val
  have hf : Function.Injective f := fun a b h =>
    Fin.castLE_injective hk2 (E.symm.injective (Subtype.ext h))
  have he : ∀ j, Even (weight (f j)) := fun j => (E.symm (Fin.castLE hk2 j)).prop
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  let γ : Fin m → ℝ := fun j => if j.val < k then 1 / k else 0
  let x : Fin m → Fin n → ℝ := fun j => if h : j.val < k then vert (f ⟨j.val, h⟩) else fun _ => 1
  have hred : ∀ (F : ℕ → ℝ), (∀ j, k ≤ j → F j = 0) → ∑ j : Fin m, F j = ∑ j : Fin k, F j := by
    intro F hF
    rw [Fin.sum_univ_eq_sum_range F m, Fin.sum_univ_eq_sum_range F k]
    symm
    apply sum_subset (range_subset_range.mpr hkm)
    intro j hj hj'
    exact hF j (by simpa using hj')
  have hmix : mixDist γ x = fun a => ∑ j, (1 / k : ℝ) * (if a = f j then 1 else 0) := by
    funext a
    unfold mixDist
    have := hred (fun j => if h : j < k then 1 / k * (if a = f ⟨j, h⟩ then 1 else 0) else 0)
      (fun j hj => by simp [not_lt.mpr hj])
    convert this using 1
    · refine sum_congr rfl fun j _ => ?_
      by_cases h : j.val < k
      · simp [γ, x, h, prodDist_vert]
      · simp [γ, h]
    · refine sum_congr rfl fun j _ => ?_
      simp [j.isLt]
  refine ⟨γ, x, fun j => by simp only [γ]; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · have := hred (fun j => if j < k then 1 / k else 0) (fun j hj => by simp [not_lt.mpr hj])
    simp only [γ]
    rw [this]
    simp [hk0.ne']
  · intro j i
    simp only [x]
    split_ifs
    · unfold vert; split_ifs <;> norm_num
    · norm_num
  · rw [hmix, C_uniform n k hk1 f hf he]

/-! ## Section VII and Appendix A: CHSH and Svetlichny -/

theorem chsh_bound (a0 a1 b0 b1 : ℤ) (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) : |chsh a0 a1 b0 b1| ≤ 2 := by
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> rcases hb0 with rfl | rfl <;>
    rcases hb1 with rfl | rfl <;> decide

theorem eps_formula (k : ℕ) :
    ((-1 : ℂ)) ^ (k * (k - 1) / 2) =
      ((1 - Complex.I) * Complex.I ^ k + (1 + Complex.I) * (-Complex.I) ^ k) / 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> simp [pow_succ, Complex.ext_iff]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      have e1 : (j + 4) * (j + 4 - 1) = j * (j - 1) + 2 * (4 * j + 6) := by
        rcases j with _ | l
        · rfl
        · rw [show l + 1 + 4 - 1 = l + 4 by omega, show l + 1 - 1 = l by omega]; ring
      have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
      rw [e1, Nat.add_mul_div_left _ _ (by norm_num), pow_add (-1 : ℂ) (j * (j - 1) / 2),
        ih j (by omega), pow_add Complex.I j 4, pow_add (-Complex.I) j 4, Complex.I_pow_four, h4,
        show (-1 : ℂ) ^ (4 * j + 6) = 1 from Even.neg_one_pow ⟨2 * j + 3, by ring⟩]
      ring

theorem eps_cast {N : ℕ} (x : Fin N → Bool) :
    ((eps x : ℤ) : ℂ) = ((1 - Complex.I) * Complex.I ^ weight x +
      (1 + Complex.I) * (-Complex.I) ^ weight x) / 2 := by
  rw [eps, Int.cast_pow, Int.cast_neg, Int.cast_one, eps_formula]

theorem pow_weight_eq {N : ℕ} (c : ℂ) (x : Fin N → Bool) :
    c ^ weight x = ∏ i, if x i then c else 1 := by
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, weight]

theorem neg_one_pow_filter {N : ℕ} (Y : Finset (Fin N)) (x : Fin N → Bool) :
    ((-1 : ℂ)) ^ (Y.filter fun i => x i = true).card = ∏ i, if x i ∧ i ∈ Y then -1 else 1 := by
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  congr 2
  ext i; simp [and_comm]

theorem sum_prod_bool_C {N : ℕ} (f : Fin N → Bool → ℂ) :
    ∑ a : Fin N → Bool, ∏ i, f i (a i) = ∏ i, (f i false + f i true) := by
  rw [← Fintype.prod_sum]
  simp [add_comm]

theorem cube_sum {N : ℕ} (c : ℂ) (Y : Finset (Fin N)) :
    ∑ x : Fin N → Bool, c ^ weight x * ((-1 : ℂ)) ^ (Y.filter fun i => x i = true).card =
      (1 - c) ^ Y.card * (1 + c) ^ (N - Y.card) := by
  simp_rw [pow_weight_eq, neg_one_pow_filter, ← prod_mul_distrib]
  rw [sum_prod_bool_C (fun i b => (if b then c else 1) * (if b ∧ i ∈ Y then -1 else 1))]
  refine Eq.trans (prod_congr rfl (g := fun i => if i ∈ Y then 1 - c else 1 + c)
    fun i _ => ?_) ?_
  · by_cases hi : i ∈ Y <;> simp [hi]; ring
  rw [Finset.prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  congr 2
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin]

theorem hhat_eq_re (N : ℕ) (Y : Finset (Fin N)) :
    (hhat N Y : ℝ) =
      (Complex.I ^ (N - Y.card) * (1 - Complex.I) ^ (N + 1)).re := by
  have hY : Y.card ≤ N := by simpa using card_le_univ Y
  have hC : ((hhat N Y : ℤ) : ℂ) =
      ((1 - Complex.I) ^ (Y.card + 1) * (1 + Complex.I) ^ (N - Y.card) +
        (1 + Complex.I) ^ (Y.card + 1) * (1 - Complex.I) ^ (N - Y.card)) / 2 := by
    unfold hhat
    push_cast
    have h1 := cube_sum Complex.I Y
    have h2 := cube_sum (-Complex.I) Y
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at h2
    have hx : ∀ x : Fin N → Bool, ((eps x : ℤ) : ℂ) * (-1 : ℂ) ^ (Y.filter fun i => x i = true).card =
        (1 - Complex.I) * Complex.I ^ weight x / 2 * (-1 : ℂ) ^ (Y.filter fun i => x i = true).card +
        (1 + Complex.I) * (-Complex.I) ^ weight x / 2 *
          (-1 : ℂ) ^ (Y.filter fun i => x i = true).card := by
      intro x; rw [eps_cast]; ring
    simp_rw [hx, sum_add_distrib]
    have r1 : ∑ x : Fin N → Bool, (1 - Complex.I) * Complex.I ^ weight x / 2 *
        (-1 : ℂ) ^ (Y.filter fun i => x i = true).card =
        (1 - Complex.I) / 2 * ((1 - Complex.I) ^ Y.card * (1 + Complex.I) ^ (N - Y.card)) := by
      rw [← h1, mul_sum]; refine sum_congr rfl fun x _ => ?_; ring
    have r2 : ∑ x : Fin N → Bool, (1 + Complex.I) * (-Complex.I) ^ weight x / 2 *
        (-1 : ℂ) ^ (Y.filter fun i => x i = true).card =
        (1 + Complex.I) / 2 * ((1 + Complex.I) ^ Y.card * (1 - Complex.I) ^ (N - Y.card)) := by
      rw [← h2, mul_sum]; refine sum_congr rfl fun x _ => ?_; ring
    rw [r1, r2]
    ring
  set w := (1 - Complex.I) ^ (Y.card + 1) * (1 + Complex.I) ^ (N - Y.card)
  have hconj : (1 + Complex.I) ^ (Y.card + 1) * (1 - Complex.I) ^ (N - Y.card) =
      starRingEnd ℂ w := by
    simp [w, map_mul, map_pow, Complex.conj_I, sub_eq_add_neg]
  have hw : w = Complex.I ^ (N - Y.card) * (1 - Complex.I) ^ (N + 1) := by
    have : (1 + Complex.I) = Complex.I * (1 - Complex.I) := by
      rw [mul_sub, mul_one, Complex.I_mul_I]; ring
    simp only [w]
    rw [this, mul_pow, show N + 1 = (Y.card + 1) + (N - Y.card) by omega, pow_add]
    ring
  rw [hconj, Complex.add_conj, hw] at hC
  have : ((hhat N Y : ℤ) : ℂ) = (((Complex.I ^ (N - Y.card) * (1 - Complex.I) ^ (N + 1)).re : ℝ) :
      ℂ) := by
    rw [hC]; push_cast; ring
  exact_mod_cast this

/-! ### Svetlichny: reduction to `ĥ`, bound, attainment, closed form -/

theorem neg_one_pow_filter_Z {N : ℕ} (Y : Finset (Fin N)) (x : Fin N → Bool) :
    ((-1 : ℤ)) ^ (Y.filter fun i => x i = true).card = ∏ i, if x i ∧ i ∈ Y then -1 else 1 := by
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  congr 2
  ext i; simp [and_comm]

theorem svetlichny_factor {N : ℕ} (A : Fin N → Bool → ℤ) (hA : IsDeterministic A) :
    svetlichny A = (∏ i, A i false) * hhat N (univ.filter fun i => A i false ≠ A i true) := by
  have hpt : ∀ x : Fin N → Bool, ∏ i, A i (x i) = (∏ i, A i false) *
      ∏ i, (if x i ∧ i ∈ univ.filter (fun i => A i false ≠ A i true) then -1 else 1) := by
    intro x
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rcases hA i false with h0 | h0 <;> rcases hA i true with h1 | h1 <;> cases x i <;>
      simp [h0, h1]
  rw [svetlichny, hhat, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hpt, neg_one_pow_filter_Z]
  ring

theorem svetlichny_reduction (N : ℕ) (A : Fin N → Bool → ℤ) (hA : IsDeterministic A) :
    |svetlichny A| = |hhat N (univ.filter fun i => A i false ≠ A i true)| := by
  rw [svetlichny_factor A hA, abs_mul, Finset.abs_prod]
  have : ∏ i, |A i false| = 1 := by
    refine prod_eq_one fun i _ => ?_
    rcases hA i false with h | h <;> simp [h]
  rw [this, one_mul]

theorem I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem abs_re_I_pow_le (m : ℕ) : |(Complex.I ^ m).re| ≤ 1 := by
  rw [I_pow_mod]
  obtain h | h | h | h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  all_goals rw [h]; norm_num [pow_succ]

theorem abs_re_I_pow_even (m : ℕ) (hm : Even m) : |(Complex.I ^ m).re| = 1 := by
  rw [I_pow_mod]
  obtain h | h : m % 4 = 0 ∨ m % 4 = 2 := by obtain ⟨r, rfl⟩ := hm; omega
  all_goals rw [h]; norm_num [pow_succ]

theorem abs_re_I_pow_mul (m : ℕ) : |(Complex.I ^ m * (1 - Complex.I)).re| = 1 := by
  rw [I_pow_mod]
  obtain h | h | h | h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  all_goals rw [h]; norm_num [pow_succ]

theorem one_sub_I_sq : (1 - Complex.I) ^ 2 = ((-2 : ℝ) : ℂ) * Complex.I := by
  rw [sub_sq, Complex.I_sq]; push_cast; ring

/-- `|ĥ(Y)|` in the two parity cases of `N`. -/
theorem hhat_abs_cases (N : ℕ) (Y : Finset (Fin N)) :
    (∀ t, N = 2 * t + 1 → |(hhat N Y : ℝ)| = 2 ^ (t + 1) * |(Complex.I ^ (N - Y.card + (t + 1))).re|)
    ∧ (∀ t, N = 2 * t → |(hhat N Y : ℝ)| = 2 ^ t) := by
  constructor
  · intro t ht
    rw [hhat_eq_re, show N + 1 = 2 * (t + 1) by omega, pow_mul, one_sub_I_sq, mul_pow,
      ← Complex.ofReal_pow, mul_left_comm, ← pow_add, Complex.re_ofReal_mul, abs_mul, abs_pow]
    norm_num
  · intro t ht
    rw [hhat_eq_re, show N + 1 = 2 * t + 1 by omega, pow_succ, pow_mul, one_sub_I_sq, mul_pow,
      ← Complex.ofReal_pow, ← mul_assoc, mul_left_comm, ← pow_add, mul_assoc,
      Complex.re_ofReal_mul, abs_mul, abs_pow, abs_re_I_pow_mul]
    norm_num

theorem hhat_abs_le (N : ℕ) (Y : Finset (Fin N)) : |hhat N Y| ≤ 2 ^ ((N + 1) / 2) := by
  have key : |(hhat N Y : ℝ)| ≤ 2 ^ ((N + 1) / 2) := by
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' N
    · rw [(hhat_abs_cases N Y).2 t ht, show (N + 1) / 2 = t by omega]
    · rw [(hhat_abs_cases N Y).1 t ht, show (N + 1) / 2 = t + 1 by omega]
      have := abs_re_I_pow_le (N - Y.card + (t + 1))
      have h2 : (0 : ℝ) ≤ 2 ^ (t + 1) := by positivity
      nlinarith
  exact_mod_cast key

theorem hhat_abs_eq (N : ℕ) (Y : Finset (Fin N)) (hY : Y.card = N / 2) :
    |hhat N Y| = 2 ^ ((N + 1) / 2) := by
  have key : |(hhat N Y : ℝ)| = 2 ^ ((N + 1) / 2) := by
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' N
    · rw [(hhat_abs_cases N Y).2 t ht, show (N + 1) / 2 = t by omega]
    · rw [(hhat_abs_cases N Y).1 t ht, show (N + 1) / 2 = t + 1 by omega,
        abs_re_I_pow_even _ ⟨t + 1, by omega⟩, mul_one]
  exact_mod_cast key

theorem svetlichny_bound (N : ℕ) (A : Fin N → Bool → ℤ) (hA : IsDeterministic A) :
    |svetlichny A| ≤ 2 ^ ((N + 1) / 2) := by
  rw [svetlichny_reduction N A hA]
  exact hhat_abs_le N _

theorem card_filter_val_lt (N m : ℕ) (hm : m ≤ N) :
    (univ.filter fun i : Fin N => i.val < m).card = m := by
  have : (univ.filter fun i : Fin N => i.val < m).map Fin.valEmbedding = range m := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← card_map, this, card_range]

theorem svetlichny_attained (N : ℕ) :
    ∃ A : Fin N → Bool → ℤ, IsDeterministic A ∧ |svetlichny A| = 2 ^ ((N + 1) / 2) := by
  refine ⟨fun i b => if i.val < N / 2 ∧ b = true then -1 else 1, ?_, ?_⟩
  · intro i b
    by_cases h : i.val < N / 2 ∧ b = true <;> simp [h]
  · rw [svetlichny_reduction]
    · apply hhat_abs_eq
      convert card_filter_val_lt N (N / 2) (Nat.div_le_self N 2) using 2
      ext i; simp
    · intro i b
      by_cases h : i.val < N / 2 ∧ b = true <;> simp [h]

/-! ### Closed form (A12) of `ĥ` -/

theorem I_eq_exp : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem I_pow_eq_exp (m : ℕ) :
    Complex.I ^ m = Complex.exp (m * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
  conv_lhs => rw [I_eq_exp]
  rw [Complex.exp_nat_mul]

theorem one_sub_I_eq_exp :
    1 - Complex.I = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 4)) : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (-(1 : ℂ) / 2 + Complex.I / 2) * h

theorem hhat_closed_form (N : ℕ) (Y : Finset (Fin N)) :
    (hhat N Y : ℝ) = Real.sqrt 2 ^ (N + 1) *
      Real.cos (Real.pi * ((N : ℝ) - 2 * Y.card - 1) / 4) := by
  have hY : Y.card ≤ N := by simpa using card_le_univ Y
  rw [hhat_eq_re]
  have hz : Complex.I ^ (N - Y.card) * (1 - Complex.I) ^ (N + 1) =
      ((Real.sqrt 2 ^ (N + 1) : ℝ) : ℂ) * Complex.exp
        (((Real.pi * ((N : ℝ) - 2 * Y.card - 1) / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [one_sub_I_eq_exp, mul_pow, I_pow_eq_exp, ← Complex.exp_nat_mul,
      mul_left_comm, ← Complex.exp_add, Complex.ofReal_pow]
    congr 2
    push_cast [Nat.cast_sub hY]
    ring
  rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-! ### Proposition 4: when `|g| = 2` -/

theorem prod_pm_one {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    ∏ i, v i = 1 ∨ ∏ i, v i = -1 := by
  have h : |∏ i, v i| = 1 := by
    rw [abs_prod]
    exact prod_eq_one fun i _ => by rcases hv i with h | h <;> simp [h]
  rcases abs_eq (zero_le_one) |>.mp h with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem gfun_vertex_iff {n : ℕ} (r s : Fin n → ℝ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    |gfun r s| = 2 ↔ ∏ i, r i = ∏ i, s i ∧ ∃ i, r i ≠ s i := by
  by_cases hrs : ∃ i, r i ≠ s i
  · obtain ⟨i, hi⟩ := hrs
    have hm : ∏ j, (r j + s j) / 2 = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      rcases hr i with h1 | h1 <;> rcases hs i with h2 | h2 <;> simp_all
    rw [gfun, hm]
    rcases prod_pm_one r hr with h1 | h1 <;> rcases prod_pm_one s hs with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
    all_goals exact ⟨i, hi⟩
  · push Not at hrs
    have hm : ∏ j, (r j + s j) / 2 = ∏ j, r j := by
      refine prod_congr rfl fun j _ => ?_
      rw [hrs j]; ring
    have hrs' : ∏ j, r j = ∏ j, s j := prod_congr rfl fun j _ => hrs j
    rw [gfun, hm, ← hrs']
    constructor
    · intro h
      have h0 : ∏ i, r i + ∏ i, r i - 2 * ∏ i, r i = 0 := by ring
      rw [h0] at h; norm_num at h
    · rintro ⟨_, i, hi⟩; exact absurd (hrs i) hi

/-- An affine function of one variable whose absolute value is at most `2` on `[-1, 1]`
and equal to `2` at an interior point has slope zero. -/
theorem slope_zero (c d x : ℝ) (hx0 : -1 < x) (hx1 : x < 1) (hp : |c + d| ≤ 2)
    (hm : |c - d| ≤ 2) (hx : |c + d * x| = 2) : d = 0 := by
  rw [abs_le] at hp hm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp hx with h | h
  · have h1 : d * (1 - x) ≥ 0 := by nlinarith
    have h2 : d * (1 + x) ≤ 0 := by nlinarith
    have h3 : 0 < 1 - x := by linarith
    have h4 : 0 < 1 + x := by linarith
    have : d ≥ 0 := by
      by_contra hd; push Not at hd; nlinarith
    have : d ≤ 0 := by
      by_contra hd; push Not at hd; nlinarith
    linarith
  · have h1 : d * (1 - x) ≤ 0 := by nlinarith
    have h2 : d * (1 + x) ≥ 0 := by nlinarith
    have h3 : 0 < 1 - x := by linarith
    have h4 : 0 < 1 + x := by linarith
    have : d ≤ 0 := by
      by_contra hd; push Not at hd; nlinarith
    have : d ≥ 0 := by
      by_contra hd; push Not at hd; nlinarith
    linarith

theorem gsum_le_two {n : ℕ} (z : Fin n ⊕ Fin n → ℝ) (hz : ∀ k, -1 ≤ z k ∧ z k ≤ 1) :
    |gsum z| ≤ 2 :=
  lemma_2 n _ _ (fun i => hz (Sum.inl i)) (fun i => hz (Sum.inr i))

theorem box_update {n : ℕ} (z : Fin n ⊕ Fin n → ℝ) (hz : ∀ k, -1 ≤ z k ∧ z k ≤ 1)
    (k : Fin n ⊕ Fin n) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) :
    ∀ l, -1 ≤ Function.update z k t l ∧ Function.update z k t l ≤ 1 := by
  intro l
  by_cases hl : l = k
  · subst hl; simpa using ht
  · rw [Function.update_of_ne hl]; exact hz l

/-- If `|g| = 2` at a point of the box, every coordinate of that point is `±1`. -/
theorem gsum_eq_two_vertex {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) :
    ∀ z : Fin n ⊕ Fin n → ℝ, (∀ k, -1 ≤ z k ∧ z k ≤ 1) → (∀ k, k ∉ S → z k = 1 ∨ z k = -1) →
      |gsum z| = 2 → ∀ k, z k = 1 ∨ z k = -1 := by
  induction S using Finset.induction_on with
  | empty => exact fun z _ hS _ k => hS k (Finset.notMem_empty k)
  | insert k S hkS ih =>
    intro z hz hS h2
    by_cases hk : z k = 1 ∨ z k = -1
    · refine ih z hz (fun l hl => ?_) h2
      by_cases hlk : l = k
      · rw [hlk]; exact hk
      · exact hS l (by simp [hlk, hl])
    · exfalso
      push Not at hk
      have hk0 : -1 < z k := lt_of_le_of_ne (hz k).1 (Ne.symm hk.2)
      have hk1 : z k < 1 := lt_of_le_of_ne (hz k).2 hk.1
      obtain ⟨c, d, hcd⟩ := gsum_multiaffine n z k
      have hx : gsum z = c + d * z k := by
        rw [← hcd, Function.update_eq_self]
      have hd : d = 0 := by
        refine slope_zero c d (z k) hk0 hk1 ?_ ?_ (hx ▸ h2)
        · have := gsum_le_two _ (box_update z hz k 1 (by norm_num))
          rwa [hcd, mul_one] at this
        · have := gsum_le_two _ (box_update z hz k (-1) (by norm_num))
          rwa [hcd, mul_neg_one, ← sub_eq_add_neg] at this
      -- both endpoints still have `|g| = 2`, so both are vertices
      have hend : ∀ t : ℝ, (t = 1 ∨ t = -1) →
          |gsum (Function.update z k t)| = 2 ∧
            ∀ l, Function.update z k t l = 1 ∨ Function.update z k t l = -1 := by
        intro t ht
        have hg : |gsum (Function.update z k t)| = 2 := by
          rw [hcd, hd, zero_mul, add_zero]; rw [hx, hd, zero_mul, add_zero] at h2; exact h2
        refine ⟨hg, ih _ (box_update z hz k t (by rcases ht with rfl | rfl <;> norm_num))
          (fun l hl => ?_) hg⟩
        by_cases hlk : l = k
        · rw [hlk, Function.update_self]; exact ht
        · rw [Function.update_of_ne hlk]; exact hS l (by simp [hlk, hl])
      obtain ⟨g1, v1⟩ := hend 1 (Or.inl rfl)
      obtain ⟨g2, v2⟩ := hend (-1) (Or.inr rfl)
      have e1 := ((gfun_vertex_iff _ _ (fun i => v1 (Sum.inl i)) (fun i => v1 (Sum.inr i))).mp
        g1).1
      have e2 := ((gfun_vertex_iff _ _ (fun i => v2 (Sum.inl i)) (fun i => v2 (Sum.inr i))).mp
        g2).1
      rcases k with i | i
      · obtain ⟨e, he⟩ := prod_update_affine (fun j => z (Sum.inl j)) i
        have a1 : ∀ t, (fun j => Function.update z (Sum.inl i) t (Sum.inl j)) =
            Function.update (fun j => z (Sum.inl j)) i t := by
          intro t; funext j; by_cases hj : j = i <;> simp [hj]
        have a2 : ∀ t, (fun j => Function.update z (Sum.inl i) t (Sum.inr j)) =
            fun j => z (Sum.inr j) := by
          intro t; funext j; simp
        rw [a1, he, a2] at e1 e2
        have hs := prod_pm_one _ (fun i => v1 (Sum.inr i))
        rw [a2] at hs
        rcases hs with hs | hs <;> rw [hs] at e1 e2 <;> linarith
      · obtain ⟨e, he⟩ := prod_update_affine (fun j => z (Sum.inr j)) i
        have a1 : ∀ t, (fun j => Function.update z (Sum.inr i) t (Sum.inr j)) =
            Function.update (fun j => z (Sum.inr j)) i t := by
          intro t; funext j; by_cases hj : j = i <;> simp [hj]
        have a2 : ∀ t, (fun j => Function.update z (Sum.inr i) t (Sum.inl j)) =
            fun j => z (Sum.inl j) := by
          intro t; funext j; simp
        rw [a1, he, a2] at e1 e2
        have hs := prod_pm_one _ (fun i => v1 (Sum.inl i))
        rw [a2] at hs
        rcases hs with hs | hs <;> rw [hs] at e1 e2 <;> linarith

theorem proposition_4 (n : ℕ) (r s : Fin n → ℝ) (hr : ∀ i, -1 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) :
    |gfun r s| = 2 ↔
      (∀ i, (r i = 1 ∨ r i = -1) ∧ (s i = 1 ∨ s i = -1)) ∧ ∏ i, r i = ∏ i, s i ∧
        ∃ i, r i ≠ s i := by
  constructor
  · intro h
    have hz : ∀ k, -1 ≤ Sum.elim r s k ∧ Sum.elim r s k ≤ 1 := by
      intro k; rcases k with i | i
      · exact hr i
      · exact hs i
    have hv := gsum_eq_two_vertex univ (Sum.elim r s) hz
      (fun k hk => absurd (mem_univ k) hk) (by simpa [gsum] using h)
    have hv' : ∀ i, (r i = 1 ∨ r i = -1) ∧ (s i = 1 ∨ s i = -1) :=
      fun i => ⟨hv (Sum.inl i), hv (Sum.inr i)⟩
    exact ⟨hv', (gfun_vertex_iff r s (fun i => (hv' i).1) (fun i => (hv' i).2)).mp h⟩
  · rintro ⟨hv, h⟩
    exact (gfun_vertex_iff r s (fun i => (hv i).1) (fun i => (hv i).2)).mpr h

end Xiang2026Coherence



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Xiang2026Coherence in
theorem solution (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    C n (twoBranch γ x y) = 1 / 4 ↔
      γ = 1 / 2 ∧ |gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1)| = 2 := by
  apply Xiang2026Coherence.equality_condition_arch <;> assumption
