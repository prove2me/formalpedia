-- Prove2me | solution 1 for BetheKS.appF_frobenius_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:17:31.488809+00:00
-- url     : https://prove2.me/submissions/475375f5-7749-4c58-ba3a-bac62c19db62

import Mathlib
import Definitions.hex_87.hex_4e.Def_BetheKS_outlierSpace

section
set_option autoImplicit false

namespace BetheKS.Dev.Frob

open Finset

lemma bessel {r : ℕ} (π : Fin r → ℝ) (ϕ : Fin r → Fin r → ℝ)
    (horth : ∀ i j, ∑ a, π a * ϕ i a * ϕ j a = if i = j then 1 else 0) (w : Fin r → ℝ)
    (hπ : ∀ a, 0 ≤ π a) :
    ∑ i, (∑ a, π a * ϕ i a * w a) ^ 2 ≤ ∑ a, π a * w a ^ 2 := by
  set β : Fin r → ℝ := fun i => ∑ a, π a * ϕ i a * w a with hβ
  set s : Fin r → ℝ := fun a => ∑ i, β i * ϕ i a with hs
  have h0 : 0 ≤ ∑ a, π a * (w a - s a) ^ 2 :=
    sum_nonneg (fun a _ => mul_nonneg (hπ a) (sq_nonneg _))
  have e1 : ∑ a, π a * w a * s a = ∑ i, β i ^ 2 := by
    calc ∑ a, π a * w a * s a = ∑ a, ∑ i, β i * (π a * ϕ i a * w a) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [hs, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ = ∑ i, β i * ∑ a, π a * ϕ i a * w a := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => by rw [mul_sum]
      _ = ∑ i, β i ^ 2 := sum_congr rfl fun i _ => by rw [sq]
  have e2 : ∑ a, π a * s a ^ 2 = ∑ i, β i ^ 2 := by
    calc ∑ a, π a * s a ^ 2 = ∑ a, ∑ i, ∑ j, β i * β j * (π a * ϕ i a * ϕ j a) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [hs, sq, sum_mul, mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, ∑ a, β i * β j * (π a * ϕ i a * ϕ j a) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ j, β i * β j * (if i = j then 1 else 0) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [← mul_sum, horth]
      _ = ∑ i, β i ^ 2 := by simp [sq]
  have : ∑ a, π a * (w a - s a) ^ 2 = ∑ a, π a * w a ^ 2 - 2 * ∑ a, π a * w a * s a + ∑ a, π a * s a ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun a _ => by ring)
  rw [this, e1, e2] at h0
  linarith



lemma core {r : ℕ} (p : SBMParams r) (ϕ : Fin r → Fin r → ℝ)
    (horth : ∀ i j, ∑ a, p.pi a * ϕ i a * ϕ j a = if i = j then 1 else 0)
    (S : Finset (Fin r)) (A : Fin r → ℝ) :
    piMin p * ∑ i ∈ S, (∑ a, ϕ i a * A a) ^ 2 ≤ ∑ a, A a ^ 2 := by
  have hπ := p.pi_pos
  have hmin : ∀ a, piMin p ≤ p.pi a := fun a => Finset.inf'_le _ (Finset.mem_univ a)
  have hminpos : 0 ≤ piMin p := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, by have := p.two_le_r; omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty) p.pi
    unfold piMin; rw [ha]; exact (hπ a).le
  have hb := bessel p.pi ϕ horth (fun a => A a / p.pi a) (fun a => (hπ a).le)
  have heq : ∀ i, ∑ a, p.pi a * ϕ i a * (A a / p.pi a) = ∑ a, ϕ i a * A a := by
    intro i; refine sum_congr rfl fun a _ => ?_
    have := (hπ a).ne'
    field_simp
  simp only [heq] at hb
  calc piMin p * ∑ i ∈ S, (∑ a, ϕ i a * A a) ^ 2
      ≤ piMin p * ∑ i, (∑ a, ϕ i a * A a) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)) hminpos
    _ ≤ piMin p * ∑ a, p.pi a * (A a / p.pi a) ^ 2 := mul_le_mul_of_nonneg_left hb hminpos
    _ = ∑ a, piMin p * (p.pi a * (A a / p.pi a) ^ 2) := by rw [mul_sum]
    _ ≤ ∑ a, A a ^ 2 := by
        refine sum_le_sum fun a _ => ?_
        have h := (hπ a)
        have : p.pi a * (A a / p.pi a) ^ 2 = A a ^ 2 / p.pi a := by field_simp
        rw [this, ← mul_div_assoc, div_le_iff₀ h]
        nlinarith [sq_nonneg (A a), hmin a]

end BetheKS.Dev.Frob
end

section
set_option autoImplicit false

namespace BetheKS

theorem chk_appF_frobenius_bound {r : ℕ} (p : SBMParams r)
    (μ : Fin r → ℝ) (ϕ : Fin r → Fin r → ℝ) (hϕ : IsPlantedEigenbasis p μ ϕ)
    {n : ℕ} (σ : Fin n → Fin r) (hσ : IsExactSize p σ)
    {m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin n)) (hU : Orthonormal ℝ U)
    (hU1 : ∀ k, inner ℝ (U k) (onesVec n) = 0) :
    piMin p * ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val ≠ 0 ∧ Real.sqrt p.d < |μ i|),
        ∑ k, (inner ℝ (U k) (WithLp.toLp 2 (ϕ i ∘ σ)) / Real.sqrt n) ^ 2 ≤
      ∑ a : Fin r, ∑ k : Fin m,
        ((1 / (n : ℝ)) * ∑ u, ((if σ u = a then (1 : ℝ) else 0) - p.pi a) * (Real.sqrt n * U k u)) ^ 2 := by
  classical
  set S := Finset.univ.filter (fun i : Fin r => i.val ≠ 0 ∧ Real.sqrt p.d < |μ i|) with hS
  have horth := hϕ.2.1
  -- A a k
  set A : Fin r → Fin m → ℝ := fun a k => ∑ u, if σ u = a then U k u else 0 with hA
  have hin : ∀ k i, inner ℝ (U k) (WithLp.toLp 2 (ϕ i ∘ σ)) = ∑ a, ϕ i a * A a k := by
    intro k i
    simp only [hA, PiLp.inner_apply, Function.comp]
    simp only [RCLike.inner_apply, conj_trivial]
    calc ∑ u, ϕ i (σ u) * U k u = ∑ u, ∑ a, ϕ i a * (if σ u = a then U k u else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [mul_ite]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hsum : ∀ k, ∑ u, U k u = 0 := by
    intro k
    have := hU1 k
    simpa [onesVec, PiLp.inner_apply] using this
  have hrhs : ∀ a k, ((1 / (n : ℝ)) * ∑ u, ((if σ u = a then (1 : ℝ) else 0) - p.pi a) * (Real.sqrt n * U k u)) ^ 2
      = (A a k) ^ 2 / n := by
    intro a k
    have h1 : ∑ u, ((if σ u = a then (1 : ℝ) else 0) - p.pi a) * (Real.sqrt n * U k u)
        = Real.sqrt n * A a k := by
      have : ∀ u, ((if σ u = a then (1 : ℝ) else 0) - p.pi a) * (Real.sqrt n * U k u)
          = Real.sqrt n * ((if σ u = a then U k u else 0) - p.pi a * U k u) := by
        intro u; split_ifs <;> ring
      simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hA]
      ring
    rw [h1]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp [hA]
    · have : (n : ℝ) ≠ 0 := by positivity
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
      field_simp
      rw [hs]
  have hlhs : ∀ k i, (inner ℝ (U k) (WithLp.toLp 2 (ϕ i ∘ σ)) / Real.sqrt n) ^ 2
      = (∑ a, ϕ i a * A a k) ^ 2 / n := by
    intro k i
    rw [hin, div_pow, Real.sq_sqrt (by positivity)]
  simp only [hrhs, hlhs]
  have hn : (0:ℝ) ≤ n := by positivity
  have : ∀ k, piMin p * ∑ i ∈ S, (∑ a, ϕ i a * A a k) ^ 2 / n ≤ ∑ a, A a k ^ 2 / n := by
    intro k
    have := Dev.Frob.core p ϕ horth S (fun a => A a k)
    rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hn
  calc piMin p * ∑ i ∈ S, ∑ k, (∑ a, ϕ i a * A a k) ^ 2 / n
      = ∑ k, piMin p * ∑ i ∈ S, (∑ a, ϕ i a * A a k) ^ 2 / n := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ k, ∑ a, A a k ^ 2 / n := Finset.sum_le_sum fun k _ => this k
    _ = _ := Finset.sum_comm

end BetheKS
end

theorem solution : type_of% @BetheKS.chk_appF_frobenius_bound := @BetheKS.chk_appF_frobenius_bound
