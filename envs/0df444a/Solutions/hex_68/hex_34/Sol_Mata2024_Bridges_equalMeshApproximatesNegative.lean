-- Prove2me | solution 1 for Mata2024.Bridges.equalMeshApproximatesNegative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:32:32.51471+00:00
-- url     : https://prove2.me/submissions/4626391c-a608-492a-b75f-91025f22ae46

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution (X : ℝ≥0→ℝ) (hX : ∀ t, ContinuousWithinAt X (Ici t) t)
    (T : ℝ≥0) (hT : 0 < T) (s : ℝ≥0) (hs : s < T) (hNeg : X s < 0) :
    ∃ m : ℕ, ∃ k : Fin (2^m+1),
      X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) < 0 := by
  have h1 : ∀ᶠ t in 𝓝[Ici s] s, X t < 0 := (hX s).eventually (gt_mem_nhds hNeg)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
  -- choose m with T/2^m < ε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (T:ℝ) / 2^m < ε := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε (by exact_mod_cast hT) : 0 < ε / T) (by norm_num : (1/2:ℝ) < 1)
    refine ⟨m, ?_⟩
    have : (1/2:ℝ)^m * T < ε := by
      rw [lt_div_iff₀ (by exact_mod_cast hT)] at hm; exact hm
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]; linarith
  set δ : ℝ≥0 := T / 2^m with hδ
  have hδpos : 0 < δ := by positivity
  have hδR : (δ:ℝ) = T / 2^m := by simp [hδ]
  -- k = ceil (s/δ)
  set k : ℕ := ⌈s / δ⌉₊ with hk
  have hsk : s ≤ k * δ := by
    have := Nat.le_ceil (s / δ)
    rwa [div_le_iff₀ hδpos] at this
  have hkδ : (k:ℝ≥0) * δ < s + δ := by
    have : (k:ℝ≥0) < s / δ + 1 := Nat.ceil_lt_add_one (zero_le)
    have := mul_lt_mul_of_pos_right this hδpos
    rwa [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at this
  have hTδ : T = 2^m * δ := by
    rw [hδ]; field_simp
  have hkle : k ≤ 2^m := by
    have : s / δ ≤ 2^m := by
      rw [div_le_iff₀ hδpos, ← hTδ]; exact hs.le
    exact Nat.ceil_le.mpr (by exact_mod_cast this)
  refine ⟨m, ⟨k, by omega⟩, ?_⟩
  have hmem : ((k:ℝ≥0) * δ) ∈ Metric.ball s ε ∩ Ici s := by
    refine ⟨?_, hsk⟩
    rw [Metric.mem_ball, NNReal.dist_eq]
    have a : (s:ℝ) ≤ ((k:ℝ≥0) * δ : ℝ≥0) := by exact_mod_cast hsk
    have b : (((k:ℝ≥0) * δ : ℝ≥0):ℝ) < s + δ := by exact_mod_cast hkδ
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact hball hmem
