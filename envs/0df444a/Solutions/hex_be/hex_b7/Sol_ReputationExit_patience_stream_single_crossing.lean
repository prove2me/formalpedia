-- Prove2me | solution 1 for ReputationExit.patience_stream_single_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:46:53.112115+00:00
-- url     : https://prove2.me/submissions/e531b821-32c8-43d1-9510-6c7a3cc351f1

import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false



namespace ReputationExit.PSCAux

open Filter Topology

lemma stream_sum (v f δ : ℝ) (hf : 0 ≤ f) (hf1 : f ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    HasSum (fun t : ℕ => δ ^ t * (v * f ^ (t + 1))) (v * f / (1 - δ * f)) := by
  have hr0 : 0 ≤ δ * f := mul_nonneg hδ0 hf
  have hr1 : δ * f < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (v * f)
  have he : (fun t : ℕ => δ ^ t * (v * f ^ (t + 1))) = fun t : ℕ => v * f * (δ * f) ^ t := by
    funext t; rw [mul_pow, pow_succ]; ring
  rw [he, div_eq_mul_inv]; exact h

lemma tail_nonneg (v v' f f' : ℝ) (hf : 0 ≤ f) (hff : f < f') {s t : ℕ} (hst : s ≤ t)
    (hs : 0 ≤ v' * f' ^ (s + 1) - v * f ^ (s + 1)) (hv : 0 ≤ v) :
    0 ≤ v' * f' ^ (t + 1) - v * f ^ (t + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hf'0 : 0 ≤ f' := by linarith
  have hpk : f ^ k ≤ f' ^ k := pow_le_pow_left₀ hf hff.le k
  have e1 : v' * f' ^ (s + k + 1) = (v' * f' ^ (s + 1)) * f' ^ k := by ring
  have e2 : v * f ^ (s + k + 1) = (v * f ^ (s + 1)) * f ^ k := by ring
  rw [e1, e2]
  have hA : v * f ^ (s + 1) ≤ v' * f' ^ (s + 1) := by linarith
  have hB : 0 ≤ v * f ^ (s + 1) := mul_nonneg hv (pow_nonneg hf _)
  have h1 : (v * f ^ (s + 1)) * f ^ k ≤ (v * f ^ (s + 1)) * f' ^ k :=
    mul_le_mul_of_nonneg_left hpk hB
  have h2 : (v * f ^ (s + 1)) * f' ^ k ≤ (v' * f' ^ (s + 1)) * f' ^ k :=
    mul_le_mul_of_nonneg_right hA (pow_nonneg hf'0 _)
  linarith

theorem main (v v' f f' : ℝ) (hv : 0 < v) (hv' : 0 < v') (hf : 0 < f) (hff : f < f') (hf' : f' ≤ 1) :
    (∃ T : ℕ, ∀ t : ℕ, v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0 ↔ t < T) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      HasSum (fun t : ℕ => δ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)))
        (v' * f' / (1 - δ * f') - v * f / (1 - δ * f))) ∧
    (∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      0 ≤ ∑' t : ℕ, δ₁ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) →
      0 < ∑' t : ℕ, δ₂ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1))) := by
  have hf'0 : 0 < f' := lt_trans hf hff
  have hsum : ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      HasSum (fun t : ℕ => δ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)))
        (v' * f' / (1 - δ * f') - v * f / (1 - δ * f)) := by
    intro δ h0 h1
    have := (stream_sum v' f' δ hf'0.le hf' h0 h1).sub (stream_sum v f δ hf.le (by linarith) h0 h1)
    refine this.congr_fun ?_
    intro t; ring
  refine ⟨?_, hsum, ?_⟩
  · -- the stream is eventually nonnegative
    have hex : ∃ t : ℕ, ¬ (v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0) := by
      have hr0 : 0 ≤ f / f' := div_nonneg hf.le hf'0.le
      have hr1 : f / f' < 1 := (div_lt_one hf'0).2 hff
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      have hpos : 0 < v' / v := div_pos hv' hv
      obtain ⟨t, ht⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
      refine ⟨t, ?_⟩
      rw [not_lt, sub_nonneg]
      have h1 : (f / f') ^ (t + 1) ≤ (f / f') ^ t := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ t)
      have h2 : (f / f') ^ (t + 1) < v' / v := lt_of_le_of_lt h1 ht
      rw [div_pow, div_lt_div_iff₀ (pow_pos hf'0 _) hv] at h2
      linarith
    classical
    refine ⟨Nat.find hex, fun t => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hc
      push Not at hc
      have h0 := Nat.find_spec hex
      push Not at h0
      have := tail_nonneg v v' f f' hf.le hff hc h0 hv.le
      linarith
    · have := Nat.find_min hex h
      push Not at this
      exact this
  · intro δ₁ δ₂ h0 h12 h2 hs
    have hδ2 : 0 ≤ δ₂ := by linarith
    rw [(hsum δ₁ h0 (by linarith)).tsum_eq] at hs
    rw [(hsum δ₂ hδ2 h2).tsum_eq]
    have d1f : 0 < 1 - δ₁ * f := by nlinarith
    have d1f' : 0 < 1 - δ₁ * f' := by nlinarith
    have d2f : 0 < 1 - δ₂ * f := by nlinarith
    have d2f' : 0 < 1 - δ₂ * f' := by nlinarith
    rw [sub_nonneg, div_le_div_iff₀ d1f d1f'] at hs
    rw [sub_pos, div_lt_div_iff₀ d2f d2f']
    -- g(δ) = v'f'(1-δf) - vf(1-δf') is affine in δ
    rcases lt_or_ge v' v with hvv | hvv
    · -- slope f f' (v - v') > 0
      have hslope : 0 < f * f' * (v - v') := by
        have := mul_pos (mul_pos hf hf'0) (sub_pos.2 hvv); linarith
      nlinarith
    · -- v ≤ v': g > 0 on [0,1]
      have g0 : v * f < v' * f' := by
        calc v * f ≤ v' * f := mul_le_mul_of_nonneg_right hvv hf.le
          _ < v' * f' := mul_lt_mul_of_pos_left hff hv'
      have g1 : v * f * (1 - f') < v' * f' * (1 - f) := by
        have : f * (1 - f') < f' * (1 - f) := by nlinarith
        have h3 : v * (f * (1 - f')) ≤ v' * (f * (1 - f')) :=
          mul_le_mul_of_nonneg_right hvv (by nlinarith)
        have h4 : v' * (f * (1 - f')) < v' * (f' * (1 - f)) := mul_lt_mul_of_pos_left this hv'
        nlinarith
      -- affine function positive at 0 and at 1, hence on [0,1]
      have e : v' * f' * (1 - δ₂ * f) - v * f * (1 - δ₂ * f') =
          (1 - δ₂) * (v' * f' - v * f) + δ₂ * (v' * f' * (1 - f) - v * f * (1 - f')) := by ring
      have : 0 < v' * f' * (1 - δ₂ * f) - v * f * (1 - δ₂ * f') := by
        rw [e]
        have := mul_pos (by linarith : (0:ℝ) < 1 - δ₂) (sub_pos.2 g0)
        have := mul_nonneg hδ2 (sub_pos.2 g1).le
        linarith
      linarith

end ReputationExit.PSCAux


open ReputationExit in
theorem solution (v v' f f' : ℝ) (hv : 0 < v) (hv' : 0 < v') (hf : 0 < f) (hff : f < f') (hf' : f' ≤ 1) :
    (∃ T : ℕ, ∀ t : ℕ, v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0 ↔ t < T) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      HasSum (fun t : ℕ => δ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)))
        (v' * f' / (1 - δ * f') - v * f / (1 - δ * f))) ∧
    (∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      0 ≤ ∑' t : ℕ, δ₁ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) →
      0 < ∑' t : ℕ, δ₂ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1))) :=
  ReputationExit.PSCAux.main v v' f f' hv hv' hf hff hf'
