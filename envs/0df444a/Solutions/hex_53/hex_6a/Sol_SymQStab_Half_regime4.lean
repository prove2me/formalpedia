-- Prove2me | solution 1 for SymQStab.Half.regime4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-13T00:02:43.678035+00:00
-- url     : https://prove2.me/submissions/959712ea-07fe-4530-a65f-c5d7d7bec301

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq

set_option autoImplicit false

open SymQStab.Spec

private theorem deficit_zero_input_pos {N : ℕ} {ρ : ℝ}
    (hlo : 9 / 10 ≤ |ρ|) (hhi : |ρ| < 1) :
    0 < deficit (N := N) ρ (fun _ => 0) := by
  have hsq : 0 < |ρ| ^ 2 := by positivity
  have hsq' : |ρ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ρ]
  have hinner : Real.sqrt (1 - |ρ| ^ 2) < Real.sqrt 1 :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [Real.sqrt_one] at hinner
  have hD : D |ρ| < Real.sqrt 2 := by
    unfold D
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hN : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hE : expect (N := N) (fun _ => D 0) = D 0 := by
    simp [expect, Fintype.card_fin, mul_comm ((2 : ℝ) ^ N), hN]
  unfold deficit
  simp only [noiseOp, mul_zero, Finset.sum_const_zero, hE]
  have hDz : D 0 = Real.sqrt 2 := by norm_num [D]
  rw [hDz]
  exact sub_pos.mpr hD

/-- Once the equality characterization is proved, continuity along the segment
from the zero function excludes a negative deficit. -/
theorem regime4_of_highRhoBoundedEq (heq : HalfHighRhoBoundedEq) :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 → 0 ≤ deficit ρ f := by
  intro N f ρ hbal hf hlo hhi
  by_contra! hneg
  let F : ℝ → ℝ := fun t => deficit ρ (fun x => t * f x)
  have hF : Continuous F := by
    unfold F deficit expect D noiseOp
    fun_prop
  have h0 : 0 < F 0 := by
    simpa [F] using deficit_zero_input_pos (N := N) hlo hhi
  have h1 : F 1 < 0 := by simpa [F] using hneg
  obtain ⟨t, ht, hroot⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hF.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨h1.le, h0.le⟩)
  have ht' : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun h => ?_
    rw [h] at hroot
    exact h1.ne hroot
  have hbal' : IsBalanced (fun x => t * f x) := by
    unfold IsBalanced at hbal ⊢
    rw [← Finset.mul_sum, hbal, mul_zero]
  have hsmall (x : Fin N → Bool) : |t * f x| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right ht.1 (hf x)
  have hbounded : IsBounded (fun x => t * f x) := fun x => (hsmall x).trans ht.2
  obtain ⟨i, hi | hi⟩ := (heq N (fun x => t * f x) ρ hbal' hbounded hlo hhi).mp hroot
  · let x : Fin N → Bool := fun _ => true
    have hx : t * f x = 1 := by simpa [x] using hi x
    have hle := hsmall x
    rw [hx, abs_one] at hle
    exact (not_le_of_gt ht') hle
  · let x : Fin N → Bool := fun _ => false
    have hx : t * f x = 1 := by simpa [x] using hi x
    have hle := hsmall x
    rw [hx, abs_one] at hle
    exact (not_le_of_gt ht') hle

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 → 0 ≤ deficit ρ f :=
  regime4_of_highRhoBoundedEq SymQStab.Half.highRhoBoundedEq
