-- Prove2me | solution 1 for RRV16.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:33:17.679954+00:00
-- url     : https://prove2.me/submissions/8d425549-7507-424c-ab8f-cc834b122e26

import Mathlib

open MeasureTheory

private theorem rrv42_grid (c s t : ℝ) (hc : 0 < c) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (n : ℕ) (u : Fin n → ℝ), (n : ℝ) ≤ 1 + 2 * s * Real.log t ∧
      (∀ j, 0 ≤ u j) ∧ ∀ b : ℝ, c ≤ b → b ≤ t * c → ∃ j, |u j * b - s| ≤ 1 := by
  have hs' : 0 < s := by linarith
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht
  let m := ⌊s * Real.log t⌋₊
  let u (j : Fin (m+1)) := s * Real.exp (-(((j.val : ℝ) + 1) / s)) / c
  refine ⟨m+1, u, ?_, ?_, ?_⟩
  · have h := Nat.floor_le (mul_nonneg hs'.le hl)
    dsimp [m]
    push_cast
    linarith [mul_nonneg hs'.le hl]
  · intro j
    dsimp [u]
    positivity
  · intro b hb hbt
    have hbc : 1 ≤ b / c := (one_le_div hc).mpr hb
    have hbc' : 0 < b / c := lt_of_lt_of_le zero_lt_one hbc
    let x := Real.log (b / c)
    have hx : 0 ≤ x := Real.log_nonneg hbc
    have hxt : x ≤ Real.log t := Real.log_le_log hbc' ((div_le_iff₀ hc).mpr hbt)
    let k := ⌊s * x⌋₊
    let j : Fin (m+1) := ⟨k, Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hxt hs'.le))⟩
    refine ⟨j, ?_⟩
    have hk : (k : ℝ) ≤ s * x := Nat.floor_le (mul_nonneg hs'.le hx)
    have hk' : s * x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one (s*x)).le
    let y := x - ((k : ℝ) + 1) / s
    have hy₁ : -(1/s) ≤ y := by
      dsimp [y]
      rw [le_sub_iff_add_le, ← neg_div, ← add_div, div_le_iff₀ hs']
      linarith
    have hy₂ : y ≤ 0 := by
      dsimp [y]
      rw [sub_nonpos, le_div_iff₀ hs']
      linarith
    have hfactor : u j * b = s * Real.exp y := by
      dsimp only [u, j, y]
      rw [Real.exp_sub, Real.exp_neg, show Real.exp x = b / c from Real.exp_log hbc']
      ring
    rw [hfactor, abs_le]
    constructor
    · have h : -(1/s) + 1 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have h' := mul_le_mul_of_nonneg_left h hs'.le
      rw [mul_add, mul_neg, mul_one_div_cancel (ne_of_gt hs'), mul_one] at h'
      linarith
    · have h := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hy₂) hs'.le
      linarith

private theorem rrv_fixed_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (s u : ℝ) (hu : 0 ≤ u) :
    μ.real {ω | s * B ω ≤ |A ω| ∧ |u * B ω - s| ≤ 1} ≤
      2 * Real.sqrt (Real.exp 1) * Real.exp (-(s ^ 2) / 2) := by
  let r := (s ^ 2 - 1) / 2
  let H (v : ℝ) := {ω | Real.exp r ≤ Real.exp (v * A ω - v ^ 2 / 2 * B ω ^ 2)}
  have markov (v : ℝ) : μ.real (H v) ≤ Real.exp (-r) := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun ω => (Real.exp_pos (v * A ω - v ^ 2 / 2 * B ω ^ 2)).le))
      (hint v) (Real.exp r)
    rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    calc
      _ = Real.exp r * μ.real (H v) := mul_comm _ _
      _ ≤ _ := hm
      _ ≤ _ := hcanonical v
  have covered : {ω | s * B ω ≤ |A ω| ∧ |u * B ω - s| ≤ 1} ⊆ H u ∪ H (-u) := by
    rintro ω ⟨ha, hb⟩
    have herr : (u * B ω - s) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ (abs_nonneg (u * B ω - s)) (by norm_num : 0 ≤ (1:ℝ))).mpr hb
    have hbase : r ≤ u * (s * B ω) - u ^ 2 / 2 * B ω ^ 2 := by
      dsimp [r]
      nlinarith only [herr]
    rcases le_total 0 (A ω) with hpos | hneg
    · left
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg hpos] at ha
      linarith only [hbase, mul_le_mul_of_nonneg_left ha hu]
    · right
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonpos hneg] at ha
      nlinarith only [hbase, mul_le_mul_of_nonneg_left ha hu]
  calc
    _ ≤ μ.real (H u ∪ H (-u)) := measureReal_mono covered
    _ ≤ μ.real (H u) + μ.real (H (-u)) := measureReal_union_le _ _
    _ ≤ Real.exp (-r) + Real.exp (-r) := add_le_add (markov _) (markov _)
    _ = _ := by
      rw [show -r = 1/2 + -(s ^ 2) / 2 by dsimp [r]; ring,
        Real.exp_add, Real.exp_half]
      ring

private theorem rrv_grid_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : Set Ω) (N : ℕ) (C : Fin N → Set Ω) (K : ℝ)
    (hcover : ∀ ω ∈ H, ∃ j, ω ∈ C j) (hcell : ∀ j, μ.real (C j) ≤ K) :
    μ.real H ≤ (N : ℝ) * K := by
  calc
    μ.real H ≤ μ.real (⋃ j, C j) := by
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro ω hω
      exact Set.mem_iUnion.mpr (hcover ω hω)
    _ ≤ ∑ j, μ.real (C j) := measureReal_iUnion_fintype_le C
    _ ≤ ∑ _j : Fin N, K := Finset.sum_le_sum fun j _ => hcell j
    _ = _ := by simp

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (_hA : Measurable A) (_hB : Measurable B)
    (_hBpos : ∀ᵐ ω ∂μ, 0 < B ω)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (c s t : ℝ) (hc : 0 < c) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    μ.real {ω | s * B ω ≤ |A ω| ∧ c ≤ B ω ∧ B ω ≤ t * c} ≤
      2 * Real.sqrt (Real.exp 1) * (1 + 2 * s * Real.log t) * Real.exp (-(s ^ 2) / 2) := by
  classical
  obtain ⟨n, u, hcount, hnonneg, hgrid⟩ := rrv42_grid c s t hc hs ht
  let H : Set Ω := {ω | s * B ω ≤ |A ω| ∧ c ≤ B ω ∧ B ω ≤ t * c}
  let C (j : Fin n) : Set Ω := {ω | s * B ω ≤ |A ω| ∧ |u j * B ω - s| ≤ 1}
  let K := 2 * Real.sqrt (Real.exp 1) * Real.exp (-(s ^ 2) / 2)
  have cover : ∀ ω ∈ H, ∃ j, ω ∈ C j := by
    rintro ω ⟨hAω, hlow, hhigh⟩
    obtain ⟨j, hj⟩ := hgrid (B ω) hlow hhigh
    exact ⟨j, hAω, hj⟩
  have each (j : Fin n) : μ.real (C j) ≤ K :=
    rrv_fixed_tail μ A B hint hcanonical s (u j) (hnonneg j)
  calc
    μ.real H ≤ (n : ℝ) * K := rrv_grid_union μ H n C K cover each
    _ ≤ (1 + 2 * s * Real.log t) * K :=
      mul_le_mul_of_nonneg_right hcount (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring
