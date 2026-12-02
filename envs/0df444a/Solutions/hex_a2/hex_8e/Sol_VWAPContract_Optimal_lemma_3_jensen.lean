-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_3_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:49.350729+00:00
-- url     : https://prove2.me/submissions/b8ccd89b-ff48-4923-8497-722ad8188b60

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open MeasureTheory Finset VWAPContract.Optimal

private lemma e_sum_pos {n : ℕ} [Nonempty (Fin n)] (e : Fin n → ℝ)
    (he : ∀ i, 0 < e i) : 0 < ∑ i, e i :=
  Finset.sum_pos (fun i _ => he i) Finset.univ_nonempty

private lemma norm_mean {n : ℕ} [Nonempty (Fin n)] (x e : Fin n → ℝ)
    (he : ∀ i, 0 < e i) (hx : ∑ i, x i = 1) :
    ∑ i, (e i / ∑ j, e j) * (x i / e i) = 1 / ∑ j, e j := by
  calc
    _ = ∑ i, x i / ∑ j, e j := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(he i).ne', (e_sum_pos e he).ne']
    _ = _ := by rw [← Finset.sum_div, hx]

private lemma norm_value {n : ℕ} [Nonempty (Fin n)] (h : ℝ → ℝ) (x e : Fin n → ℝ)
    (he : ∀ i, 0 < e i) :
    ∑ i, (e i / ∑ j, e j) * ((x i / e i) * h (x i / e i)) =
      (∑ i, h (x i / e i) * x i) / ∑ j, e j := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(he i).ne', (e_sum_pos e he).ne']

theorem solution
    (h : ℝ → ℝ) (hconv : StrictConvexOn ℝ (Set.Ici 0) (fun y => y * h y)) :
    ∀ (n : ℕ) (x e : Fin n → ℝ), IsSchedule x → (∀ t, 0 < e t) →
      h (1 / ∑ t, e t) ≤ ∑ t, h (x t / e t) * x t ∧
      (h (1 / ∑ t, e t) = ∑ t, h (x t / e t) * x t ↔ ∀ t, x t = xFB e t) := by
  intro n x e hx he
  cases n with
  | zero => simp [IsSchedule] at hx
  | succ n =>
    have hs := e_sum_pos e he
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), 0 < e i / ∑ j, e j :=
      fun i _ => div_pos (he i) hs
    have hw1 : ∑ i, e i / ∑ j, e j = 1 := by
      rw [← Finset.sum_div, div_self hs.ne']
    have hp : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), x i / e i ∈ Set.Ici (0 : ℝ) :=
      fun i _ => div_nonneg (hx.1 i) (he i).le
    have hJ := hconv.convexOn.map_sum_le (fun i hi => (hw i hi).le) hw1 hp
    have hEq := hconv.map_sum_eq_iff hw hw1 hp
    simp only [smul_eq_mul] at hJ hEq
    rw [norm_mean x e he hx.2, norm_value h x e he, one_div_mul_eq_div] at hJ
    rw [norm_mean x e he hx.2, norm_value h x e he, one_div_mul_eq_div] at hEq
    constructor
    · exact (div_le_div_iff_of_pos_right hs).mp hJ
    · rw [div_left_inj' hs.ne'] at hEq
      rw [hEq]
      simp only [Finset.mem_univ, forall_true_left]
      apply forall_congr'
      intro i
      rw [div_eq_iff (he i).ne']
      simp only [xFB]
      congr 1
      ring
