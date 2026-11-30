-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_slack_rescaling_squared_lagrangian_dual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:51.929366+00:00
-- url     : https://prove2.me/submissions/bddc080d-954f-4a07-a49f-97612df6e993

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) :
    let K : I → I → ℝ := fun r q =>
      inner ℝ (v r) (v q) + if own r = own q then (n : ℝ) / (C * (√(Δ r) * √(Δ q))) else 0
    let Θ : ℝ := ∑ r, α r - 1 / 2 * ∑ r, ∑ q, α r * α q * K r q
    let L : E → (Fin n → ℝ) → ℝ := fun w ξ => 1 / 2 * ‖w‖ ^ 2 + C / (2 * n) * ∑ i, ξ i ^ 2 -
      ∑ r, α r * (inner ℝ w (v r) - 1 + ξ (own r) / √(Δ r))
    let wstar : E := ∑ r, α r • v r
    let ξstar : Fin n → ℝ := fun i => ∑ r, if own r = i then (n : ℝ) * α r / (C * √(Δ r)) else 0
    (∀ (w : E) (ξ : Fin n → ℝ), Θ ≤ L w ξ) ∧ L wstar ξstar = Θ ∧
    (∀ (w : E) (ξ : Fin n → ℝ), (∀ r, 1 - ξ (own r) / √(Δ r) ≤ inner ℝ w (v r)) → (∀ r, 0 ≤ α r) →
      Θ ≤ 1 / 2 * ‖w‖ ^ 2 + C / (2 * n) * ∑ i, ξ i ^ 2) := by
  intro K Θ L wstar ξstar
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set u : E := ∑ r, α r • v r with hu
  set s : Fin n → ℝ := fun i => ∑ r, if own r = i then α r / √(Δ r) else 0 with hs
  have hsq : ∀ r, 0 < √(Δ r) := fun r => Real.sqrt_pos.2 (hΔ r)
  -- the quadratic form splits into ‖u‖² and the instance-block part
  have hnorm : ‖u‖ ^ 2 = ∑ r, ∑ q, α r * α q * inner ℝ (v r) (v q) := by
    rw [hu, ← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun r _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
  have hblock : ∑ r, ∑ q, α r * α q * (if own r = own q then (n : ℝ) / (C * (√(Δ r) * √(Δ q))) else 0)
      = n / C * ∑ i, s i ^ 2 := by
    have e1 : ∀ i, s i ^ 2 = ∑ r, ∑ q, (if own r = i then α r / √(Δ r) else 0) *
        (if own q = i then α q / √(Δ q) else 0) := by
      intro i; rw [hs, sq, sum_mul_sum]
    simp_rw [e1]
    have hterm : ∀ r q, α r * α q * (if own r = own q then (n : ℝ) / (C * (√(Δ r) * √(Δ q))) else 0) =
        n / C * ∑ i, (if own r = i then α r / √(Δ r) else 0) * (if own q = i then α q / √(Δ q) else 0) := by
      intro r q
      rw [Finset.sum_eq_single (own r)]
      · by_cases h : own r = own q
        · rw [if_pos h, if_pos rfl, if_pos h.symm]
          have := hsq r; have := hsq q
          field_simp
        · rw [if_neg h, if_neg (Ne.symm h)]; simp
      · intro i _ hi; rw [if_neg (Ne.symm hi)]; simp
      · simp
    rw [sum_congr rfl fun r _ => sum_congr rfl fun q _ => hterm r q]
    rw [show ∀ F : I → I → Fin n → ℝ, ∑ r, ∑ q, (n : ℝ) / C * ∑ i, F r q i =
        n / C * ∑ r, ∑ q, ∑ i, F r q i from fun F => by simp only [mul_sum]]
    congr 1
    calc _ = ∑ r, ∑ i, ∑ q, (if own r = i then α r / √(Δ r) else 0) *
          (if own q = i then α q / √(Δ q) else 0) := sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hΘ : Θ = ∑ r, α r - 1 / 2 * ‖u‖ ^ 2 - n / (2 * C) * ∑ i, s i ^ 2 := by
    simp only [Θ, K, mul_add, sum_add_distrib]
    rw [hblock, ← hnorm]; field_simp; ring
  -- the Lagrangian in completed-square form
  have hL : ∀ w ξ, L w ξ = Θ + 1 / 2 * ‖w - u‖ ^ 2 + C / (2 * n) * ∑ i, (ξ i - n / C * s i) ^ 2 := by
    intro w ξ
    have e1 : ∑ r, α r * (inner ℝ w (v r) - 1 + ξ (own r) / √(Δ r)) =
        inner ℝ w u - ∑ r, α r + ∑ i, ξ i * s i := by
      have a1 : ∑ r, α r * inner ℝ w (v r) = inner ℝ w u := by
        rw [hu, inner_sum]; exact sum_congr rfl fun r _ => by rw [real_inner_smul_right]
      have a2 : ∑ r, α r * (ξ (own r) / √(Δ r)) = ∑ i, ξ i * s i := by
        simp only [hs, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (own r)]
        · rw [if_pos rfl]; ring
        · intro i _ hi; rw [if_neg (Ne.symm hi)]; simp
        · simp
      rw [← a1, ← a2, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have e2 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w u + ‖u‖ ^ 2 := norm_sub_sq_real w u
    have e3 : ∑ i, (ξ i - n / C * s i) ^ 2 =
        ∑ i, ξ i ^ 2 - 2 * (n / C) * ∑ i, ξ i * s i + (n / C) ^ 2 * ∑ i, s i ^ 2 := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    simp only [L]
    rw [e1, hΘ, e2, e3]
    field_simp
    ring
  have hξs : ξstar = fun i => n / C * s i := by
    funext i; simp only [ξstar, hs, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · have := hsq r; field_simp
    · simp
  have hc : 0 ≤ C / (2 * n) := by positivity
  refine ⟨fun w ξ => ?_, ?_, fun w ξ hfeas hα => ?_⟩
  · rw [hL]
    have : 0 ≤ ∑ i, (ξ i - n / C * s i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    nlinarith [sq_nonneg ‖w - u‖]
  · rw [hL, hξs]; simp [hu, wstar]
  · have h1 : Θ ≤ L w ξ := by
      rw [hL]
      have : 0 ≤ ∑ i, (ξ i - n / C * s i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      nlinarith [sq_nonneg ‖w - u‖]
    have h2 : 0 ≤ ∑ r, α r * (inner ℝ w (v r) - 1 + ξ (own r) / √(Δ r)) :=
      sum_nonneg fun r _ => mul_nonneg (hα r) (by linarith [hfeas r])
    simp only [L] at h1
    linarith
