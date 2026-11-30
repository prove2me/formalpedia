-- Prove2me | solution 1 for NullConeAppendixE.signed_limit_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:22:28.980172+00:00
-- url     : https://prove2.me/submissions/7a227554-235d-4dd3-95a0-2aeb73318a40

import Mathlib

open Filter
open scoped BigOperators Topology

theorem solution :
    let H := lp (fun _ : ℕ => ℂ) 2
    let e : HilbertBasis ℕ ℂ H := .ofRepr (LinearIsometryEquiv.refl ℂ H)
    ∃ X : H →L[ℂ] H,
      (∀ x y : H,
        Summable (fun i => ‖inner ℂ x (e i) * inner ℂ (e i) y‖) ∧
        (∑' i, inner ℂ x (e i) * inner ℂ (e i) y) = inner ℂ x y ∧
        (∑' i, ‖inner ℂ x (e i) * inner ℂ (e i) y‖) ≤ ‖x‖ * ‖y‖) ∧
      Tendsto (fun P : Finset ℕ => ∑ i ∈ P, (inner ℂ (e i) (X (e i))).re) atTop (𝓝 1) ∧
      Tendsto (fun P : Finset ℕ => ∑ i ∈ P, (inner ℂ (e i) (e i)).re) atTop atTop := by
  intro H e
  have he : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1:ℂ) else 0 :=
    fun i j => orthonormal_iff_ite.mp e.orthonormal i j
  let X : H →L[ℂ] H := (innerSL ℂ (e 0)).smulRight (e 0)
  refine ⟨X, ?_, ?_, ?_⟩
  · intro x y
    have hterm : ∀ i, ‖inner ℂ x (e i) * inner ℂ (e i) y‖
        = ‖inner ℂ (e i) x‖ * ‖inner ℂ (e i) y‖ := by
      intro i
      rw [norm_mul, norm_inner_symm]
    have hfin : ∀ s : Finset ℕ,
        ∑ i ∈ s, ‖inner ℂ x (e i) * inner ℂ (e i) y‖ ≤ ‖x‖ * ‖y‖ := by
      intro s
      simp_rw [hterm]
      have h1 : (∑ i ∈ s, ‖inner ℂ (e i) x‖ * ‖inner ℂ (e i) y‖) ^ 2
          ≤ (∑ i ∈ s, ‖inner ℂ (e i) x‖ ^ 2) * (∑ i ∈ s, ‖inner ℂ (e i) y‖ ^ 2) := by
        first
          | exact Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖inner ℂ (e i) x‖)
              (fun i => ‖inner ℂ (e i) y‖)
          | exact Finset.sum_mul_sq_le_sq_mul_sq s _ _
      have h2 : ∑ i ∈ s, ‖inner ℂ (e i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        first
          | exact e.orthonormal.sum_inner_products_le
          | exact e.orthonormal.sum_inner_products_le x
          | exact e.orthonormal.sum_inner_products_le (x := x)
      have h3 : ∑ i ∈ s, ‖inner ℂ (e i) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        first
          | exact e.orthonormal.sum_inner_products_le
          | exact e.orthonormal.sum_inner_products_le y
          | exact e.orthonormal.sum_inner_products_le (x := y)
      have h5 : 0 ≤ ∑ i ∈ s, ‖inner ℂ (e i) y‖ ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h6 : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h7 : (∑ i ∈ s, ‖inner ℂ (e i) x‖ * ‖inner ℂ (e i) y‖) ^ 2
          ≤ (‖x‖ * ‖y‖) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_le_mul h2 h3 h5 (sq_nonneg _)
          _ = (‖x‖ * ‖y‖) ^ 2 := by ring
      nlinarith [h7, h6]
    have hsum : Summable (fun i => ‖inner ℂ x (e i) * inner ℂ (e i) y‖) := by
      first
        | exact summable_of_sum_le (fun i => norm_nonneg _) hfin
        | exact summable_of_sum_le (fun i => by positivity) hfin
    exact ⟨hsum, e.tsum_inner_mul_inner x y, le_of_tendsto hsum.hasSum (Filter.Eventually.of_forall hfin)⟩
  · have hX : ∀ i, (inner ℂ (e i) (X (e i))).re = if i = 0 then 1 else 0 := by
      intro i
      have hXi : X (e i) = inner ℂ (e 0) (e i) • e 0 := by
        first | rfl | simp [X]
      rw [hXi, inner_smul_right, he, he]
      by_cases h : i = 0
      · subst h; simp
      · simp [h, Ne.symm h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with P hP
    have h0 : (0:ℕ) ∈ P := Finset.singleton_subset_iff.mp hP
    have hs : ∑ i ∈ P, (inner ℂ (e i) (X (e i))).re = 1 := by
      rw [Finset.sum_eq_single 0]
      · (simp only [hX 0]) <;> simp
      · intro b _ hb
        simp only [hX b, if_neg hb]
      · intro h
        exact absurd h0 h
    exact hs.symm
  · have hd : ∀ i, (inner ℂ (e i) (e i)).re = 1 := by
      intro i
      rw [he]
      simp
    simp only [hd, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Finset.range ⌈b⌉₊, fun P hP => ?_⟩
    have h1 : (Finset.range ⌈b⌉₊).card ≤ P.card := Finset.card_le_card hP
    rw [Finset.card_range] at h1
    calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
      _ ≤ (P.card : ℝ) := by exact_mod_cast h1
#print axioms solution
