-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a292500
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:26.585489+00:00
-- url     : https://prove2.me/submissions/8e20e38c-9ce2-4756-bfa9-8e02d71fb78b

import Mathlib
import Definitions.hex_55.hex_a9.Def_Sublemma_Rem_oeis_a292500

set_option autoImplicit false

open Problem
open Filter Topology

open Problem Filter Topology Finset Real


def q (n : ℕ) := n^2/4

lemma r1 (a b : ℕ) : a*b ≤ q (a+b) :=
  (Nat.le_div_iff_mul_le (by decide)).2 (by nlinarith [sq_nonneg ((a:ℤ)-b)])

lemma r2 (a b : ℕ) : q a + q b ≤ q (a+b) :=
  (Nat.le_div_iff_mul_le (by decide)).2 (by
    unfold q; nlinarith only [Nat.div_mul_le_self (a^2) 4,Nat.div_mul_le_self (b^2) 4,Nat.zero_le (a*b)])

lemma r3 : ∀ k, (2*k-1)*3 ≤ 3^k
  | 0 | 1 => by decide
  | k+2 => by have := r3 (k+1); rw [pow_succ]; omega

lemma r4 (L : List ℕ) : (L.map (2*·-1)).prod * 3^L.length ≤ 3^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, pow_succ, pow_add]
    have := Nat.mul_le_mul (r3 k) ih
    linarith

lemma wu {n : ℕ} (c : Composition n) : weight c ≤ 3^q n := by
  have le := c.length_le
  have P : (c.blocks.map (fun k => 2*k-1)).prod ≤ 3^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=3^c.length) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel le]
    simpa [Composition.blocks_length] using r4 c.blocks
  have R : (n-c.length)*c.length ≤ q n := by
    simpa only [Nat.sub_add_cancel le] using r1 (n-c.length) c.length
  calc
    weight c ≤ (3^(n-c.length))^c.length := Nat.pow_le_pow_left P _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) R

lemma wi (n : ℕ) : ∃ c : Composition n, 3^q n ≤ 3^n*weight c := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> [refine ⟨⟨List.replicate k 2, by simp, by simp [mul_comm]⟩, ?_⟩;
    refine ⟨⟨1::List.replicate k 2, by simp, by simp [mul_comm, add_comm]⟩, ?_⟩] <;>
  simp [weight, Composition.length, ← pow_mul, ← pow_add, q] <;> exact Nat.pow_le_pow_right (by norm_num) (by ring_nf; omega)

lemma lN (n : ℕ) : 0 ≤ logCoeff n := sum_nonneg fun _ _ => by positivity

lemma pn (L : List ℕ) : 0 ≤ (L.map logCoeff).prod := List.prod_nonneg (by simp [lN])

lemma lb (n : ℕ) :
    logCoeff n ≤ (2:ℝ)^n*3^q n ∧
    (0<n → (3:ℝ)^q n ≤ (3:ℝ)^(2*n)*logCoeff n) := by
  have up (c : Composition n) : (weight c:ℝ)/c.length ≤ (3:ℝ)^q n := by
    rcases c.length.eq_zero_or_pos with h | h
    · simp [h]
    exact (div_le_self (by positivity) (by exact_mod_cast h)).trans (by exact_mod_cast wu c)
  constructor
  · calc
      logCoeff n ≤ ∑ _c : Composition n, (3:ℝ)^q n := sum_le_sum fun c _ => up c
      _ = (2:ℝ)^(n-1)*3^q n := by simp [composition_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  · intro hn
    obtain ⟨c,hc⟩ := wi n
    have p : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have sz : (c.length:ℝ) ≤ (3:ℝ)^n := by
      exact_mod_cast c.length_le.trans (Nat.lt_pow_self (by decide)).le
    have sub : (weight c:ℝ)/c.length ≤ logCoeff n :=
      single_le_sum (f:=fun d : Composition n => (weight d:ℝ)/d.length)
        (fun _ _ => by positivity) (mem_univ c)
    have W : (weight c:ℝ) ≤ (3:ℝ)^n*logCoeff n := by
      calc
        _ = (c.length:ℝ)*((weight c:ℝ)/c.length) := by field_simp
        _ ≤ _ := mul_le_mul sz sub (by positivity) (by positivity)
    calc
      (3:ℝ)^q n ≤ (3:ℝ)^n*(weight c:ℝ) := by exact_mod_cast hc
      _ ≤ (3:ℝ)^n*((3:ℝ)^n*logCoeff n) := mul_le_mul_of_nonneg_left W (by positivity)
      _ = _ := by rw [two_mul,pow_add]; ring

lemma ob (L : List ℕ) :
    (L.map logCoeff).prod ≤ (2:ℝ)^L.sum*3^q L.sum := by
  induction L with
  | nil => norm_num [q]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ ((2:ℝ)^k*3^q k)*((2:ℝ)^L.sum*3^q L.sum) :=
        mul_le_mul (lb k).1 ih (pn L) (by positivity)
      _ = (2:ℝ)^(k+L.sum)*3^(q k+q L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (r2 k L.sum)) (by positivity)

lemma cb (n : ℕ) (hn : 0<n) :
    (3:ℝ)^q n ≤ (3:ℝ)^(2*n)*term n ∧ term n ≤ (4:ℝ)^n*3^q n ∧ 0 ≤ term n := by
  have o1 : logCoeff n ≤ term n := by
    let c : Composition n := ⟨[n],by simpa using hn,by simp⟩
    have h := single_le_sum (f:=fun d : Composition n =>
      (d.blocks.map logCoeff).prod/(d.length.factorial:ℝ))
      (fun d _ => div_nonneg (pn _) (by positivity)) (mem_univ c)
    simpa [c,Composition.length,term] using h
  refine ⟨((lb n).2 hn).trans (mul_le_mul_of_nonneg_left o1 (by positivity)),?_,?_⟩
  · have h (c : Composition n) : (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ) ≤
        (2:ℝ)^n*3^q n := by
      have fact : (1:ℝ) ≤ c.length.factorial := by exact_mod_cast Nat.factorial_pos c.length
      exact (div_le_self (pn _) fact).trans (by simpa using ob c.blocks)
    calc
      term n ≤ ∑ _c : Composition n, (2:ℝ)^n*3^q n := sum_le_sum fun c _ => h c
      _ = (2:ℝ)^(n-1)*((2:ℝ)^n*3^q n) := by simp [composition_card]
      _ ≤ (2:ℝ)^n*((2:ℝ)^n*3^q n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num
  · exact (lN n).trans o1

theorem solution :
    Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have low : Tendsto (fun n : ℕ => (3:ℝ)^((1:ℝ)/4-(1/(n:ℝ))^2-2*(1/(n:ℝ)))) atTop
      (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
    have e := ((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)).sub (inv.const_mul 2)
    simpa [Function.comp_def] using
      (continuous_const_rpow (by norm_num : (3:ℝ)≠0)).continuousAt.tendsto.comp e
  have high : Tendsto (fun n : ℕ => (4:ℝ)^(1/(n:ℝ))*3^((1:ℝ)/4)) atTop
      (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
    have e := (continuous_const_rpow (by norm_num : (4:ℝ)≠0)).continuousAt.tendsto.comp inv
    simpa using e.mul_const ((3:ℝ)^((1:ℝ)/4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,_,_⟩ := cb n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have bL : (3:ℝ)^((q n:ℝ)-((2*n:ℕ):ℝ)) ≤ term n := by
      rw [rpow_sub (by norm_num),rpow_natCast,rpow_natCast,div_le_iff₀ (by positivity)]
      simpa only [mul_comm] using lo
    have h := rpow_le_rpow (by positivity) bL (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←rpow_mul (by norm_num : (0:ℝ)≤3)] at h
    apply le_trans _ h
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have rR : (n:ℝ)^2 < ((q n:ℝ)+1)*4 := by exact_mod_cast (by unfold q; omega : n^2 < (q n+1)*4)
    push_cast
    field_simp [hp.ne']
    nlinarith only [rR]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,hi,nonneg⟩ := cb n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := rpow_le_rpow nonneg hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [mul_rpow (by positivity) (by positivity),
        ←rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
        ←rpow_natCast_mul (by norm_num : (0:ℝ)≤3)] at h
    rw [show (n:ℝ)*(1/(n:ℝ)^2)=1/n by field_simp] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have rR : (q n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast (by unfold q; omega : q n*4 ≤ n^2)
    field_simp [hp.ne']
    linarith
