-- Prove2me | solution 1 for ChoresWMMS.ELB.geometric_capacity_profile
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:11:16.885589+00:00
-- url     : https://prove2.me/submissions/89bbbc95-34a8-42e5-968c-f22d5d9aa72f

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) :
    (∀ ℓ : ℕ, (t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ)) / (t * g t ^ ℓ / ((ℓ : ℝ) + 3)) =
        ((t : ℝ) + 1) * ((ℓ : ℝ) + 3) / ((t : ℝ) * ((ℓ : ℝ) + 4))) ∧
    t * g t ^ (t - 3) / (((t - 3 : ℕ) : ℝ) + 3) = q t ∧
    t * g t ^ (t - 2) / (((t - 2 : ℕ) : ℝ) + 3) = q t ∧
    (∀ ℓ : ℕ, ℓ + 3 < t →
        t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ) < t * g t ^ ℓ / ((ℓ : ℝ) + 3)) ∧
    (∀ ℓ : ℕ, t < ℓ + 3 →
        t * g t ^ ℓ / ((ℓ : ℝ) + 3) < t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ)) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hg : g t = ((t : ℝ) + 1) / t := by unfold g; field_simp
  have hgpos : 0 < g t := by rw [hg]; positivity
  have key : ∀ ℓ : ℕ, t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ) =
      (t * g t ^ ℓ / ((ℓ : ℝ) + 3)) * (((t : ℝ) + 1) * ((ℓ : ℝ) + 3) / ((t : ℝ) * ((ℓ : ℝ) + 4))) := by
    intro ℓ
    rw [pow_succ, hg]; push_cast
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    rw [key]
    have : 0 < t * g t ^ ℓ / ((ℓ : ℝ) + 3) := by positivity
    field_simp
  · have : (((t - 3 : ℕ) : ℝ) + 3) = t := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, q]; field_simp
  · have : (((t - 2 : ℕ) : ℝ) + 3) = t + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, q, show t - 2 = (t - 3) + 1 by omega, pow_succ, hg]
    field_simp
  · intro ℓ hℓ
    rw [key]
    have hf : 0 < t * g t ^ ℓ / ((ℓ : ℝ) + 3) := by positivity
    have hr : ((t : ℝ) + 1) * ((ℓ : ℝ) + 3) / ((t : ℝ) * ((ℓ : ℝ) + 4)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (ℓ : ℝ) + 3 < t := by exact_mod_cast hℓ
      nlinarith
    exact mul_lt_of_lt_one_right hf hr
  · intro ℓ hℓ
    rw [key]
    have hf : 0 < t * g t ^ ℓ / ((ℓ : ℝ) + 3) := by positivity
    have hr : 1 < ((t : ℝ) + 1) * ((ℓ : ℝ) + 3) / ((t : ℝ) * ((ℓ : ℝ) + 4)) := by
      rw [one_lt_div (by positivity)]
      have : (t : ℝ) < ℓ + 3 := by exact_mod_cast hℓ
      nlinarith
    exact lt_mul_of_one_lt_right hf hr
