-- Prove2me | solution 1 for ReputationExit.proposition_B1_single_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:42.219748+00:00
-- url     : https://prove2.me/submissions/43cccda7-9199-4f12-bfaa-9a81a629e076

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false



namespace ReputationExit.PBAux

lemma geom_shift (δ f : ℝ) (h0 : 0 ≤ δ * f) (h1 : δ * f < 1) :
    HasSum (fun t : ℕ => δ ^ t * f ^ (t + 1)) (f / (1 - δ * f)) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left f
  have e : (fun t : ℕ => δ ^ t * f ^ (t + 1)) = fun i => f * (δ * f) ^ i := by
    funext t; rw [mul_pow, pow_succ]; ring
  rw [e, div_eq_mul_inv]; exact h

theorem patience_main (v v' f f' : ℝ) (hv : 0 < v) (hv' : 0 < v') (hf : 0 < f) (hff : f < f')
    (hf' : f' ≤ 1) :
    (∃ T : ℕ, ∀ t : ℕ, v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0 ↔ t < T) ∧
    ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      0 ≤ ∑' t : ℕ, δ₁ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) →
      0 < ∑' t : ℕ, δ₂ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) := by
  have hf'0 : 0 < f' := hf.trans hff
  constructor
  · -- the sign of `b_t` crosses once, from below
    let P : ℕ → Prop := fun t => 0 ≤ v' * f' ^ (t + 1) - v * f ^ (t + 1)
    have hmono : ∀ t, P t → P (t + 1) := by
      intro t ht
      simp only [P] at ht ⊢
      have h1 : v * f ^ (t + 1) * f' ≤ v' * f' ^ (t + 1) * f' :=
        mul_le_mul_of_nonneg_right (by linarith) hf'0.le
      have h2 : v * f ^ (t + 1) * f ≤ v * f ^ (t + 1) * f' :=
        mul_le_mul_of_nonneg_left hff.le (by positivity)
      have e1 : v' * f' ^ (t + 1 + 1) = v' * f' ^ (t + 1) * f' := by ring
      have e2 : v * f ^ (t + 1 + 1) = v * f ^ (t + 1) * f := by ring
      rw [e1, e2]; linarith
    have hex : ∃ t, P t := by
      have hr0 : 0 ≤ f / f' := (div_pos hf hf'0).le
      have hr1 : f / f' < 1 := (div_lt_one hf'0).2 hff
      obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hv' hv) hr1
      refine ⟨t, ?_⟩
      simp only [P]
      have hpow : (f / f') ^ (t + 1) ≤ (f / f') ^ t := pow_le_pow_of_le_one hr0 hr1.le (by omega)
      have h3 : (f / f') ^ (t + 1) * v < v' := by
        have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hpow ht) hv
        rwa [div_mul_cancel₀ _ hv.ne'] at this
      rw [div_pow] at h3
      have hp : 0 < f' ^ (t + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at h3
      linarith
    classical
    have key : ∀ s, Nat.find hex ≤ s → P s := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact Nat.find_spec hex
      | succ k _ ih => exact hmono k ih
    refine ⟨Nat.find hex, fun t => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hlt
      push_neg at hlt
      exact absurd (key t hlt) (not_le.2 h)
    · have := Nat.find_min hex h
      simp only [P, not_le] at this
      exact this
  · intro δ₁ δ₂ hδ₁ h12 hδ₂ h0
    have hsum : ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∑' t : ℕ, δ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) =
          v' * (f' / (1 - δ * f')) - v * (f / (1 - δ * f)) := by
      intro δ hδ0 hδ1
      have hA := (geom_shift δ f' (by positivity) (by nlinarith)).mul_left v'
      have hB := (geom_shift δ f (by positivity) (by nlinarith)).mul_left v
      have := hA.sub hB
      rw [← this.tsum_eq]
      congr 1; funext t; ring
    rw [hsum δ₁ hδ₁ (h12.trans hδ₂)] at h0
    rw [hsum δ₂ (hδ₁.trans h12) hδ₂]
    have a1 : 0 < 1 - δ₁ * f' := by nlinarith
    have a2 : 0 < 1 - δ₂ * f' := by nlinarith
    have b1 : 0 < 1 - δ₁ * f := by nlinarith
    have b2 : 0 < 1 - δ₂ * f := by nlinarith
    have e1 : v' * (f' / (1 - δ₁ * f')) - v * (f / (1 - δ₁ * f)) =
        (v' * f' * (1 - δ₁ * f) - v * f * (1 - δ₁ * f')) / ((1 - δ₁ * f') * (1 - δ₁ * f)) := by
      rw [eq_div_iff (mul_pos a1 b1).ne']
      have hx : f' / (1 - δ₁ * f') * (1 - δ₁ * f') = f' := div_mul_cancel₀ _ a1.ne'
      have hy : f / (1 - δ₁ * f) * (1 - δ₁ * f) = f := div_mul_cancel₀ _ b1.ne'
      linear_combination (v' * (1 - δ₁ * f)) * hx - (v * (1 - δ₁ * f')) * hy
    have e2 : v' * (f' / (1 - δ₂ * f')) - v * (f / (1 - δ₂ * f)) =
        (v' * f' * (1 - δ₂ * f) - v * f * (1 - δ₂ * f')) / ((1 - δ₂ * f') * (1 - δ₂ * f)) := by
      rw [eq_div_iff (mul_pos a2 b2).ne']
      have hx : f' / (1 - δ₂ * f') * (1 - δ₂ * f') = f' := div_mul_cancel₀ _ a2.ne'
      have hy : f / (1 - δ₂ * f) * (1 - δ₂ * f) = f := div_mul_cancel₀ _ b2.ne'
      linear_combination (v' * (1 - δ₂ * f)) * hx - (v * (1 - δ₂ * f')) * hy
    rw [e1] at h0; rw [e2]
    have hn1 : 0 ≤ v' * f' * (1 - δ₁ * f) - v * f * (1 - δ₁ * f') := by
      by_contra hc; push_neg at hc
      have := div_neg_of_neg_of_pos hc (mul_pos a1 b1); linarith
    apply div_pos _ (mul_pos a2 b2)
    -- `(1-δf')/(1-δf)` is strictly decreasing in `δ`
    have hg : (1 - δ₂ * f') * (1 - δ₁ * f) < (1 - δ₁ * f') * (1 - δ₂ * f) := by nlinarith
    have hB : 0 < v * f := mul_pos hv hf
    have k1 : v * f * ((1 - δ₂ * f') * (1 - δ₁ * f)) < v * f * ((1 - δ₁ * f') * (1 - δ₂ * f)) :=
      mul_lt_mul_of_pos_left hg hB
    have k2 : v * f * (1 - δ₁ * f') * (1 - δ₂ * f) ≤ v' * f' * (1 - δ₁ * f) * (1 - δ₂ * f) :=
      mul_le_mul_of_nonneg_right (by linarith) b2.le
    have k3 : (v * f * (1 - δ₂ * f')) * (1 - δ₁ * f) < (v' * f' * (1 - δ₂ * f)) * (1 - δ₁ * f) := by
      nlinarith
    have := lt_of_mul_lt_mul_right k3 b1.le
    linarith

end ReputationExit.PBAux


theorem solution (v v' f f' : ℝ) (hv : 0 < v) (hv' : 0 < v') (hf : 0 < f) (hff : f < f')
    (hf' : f' ≤ 1) :
    (∃ T : ℕ, ∀ t : ℕ, v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0 ↔ t < T) ∧
    ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      0 ≤ ∑' t : ℕ, δ₁ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) →
      0 < ∑' t : ℕ, δ₂ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) :=
  ReputationExit.PBAux.patience_main v v' f f' hv hv' hf hff hf'
