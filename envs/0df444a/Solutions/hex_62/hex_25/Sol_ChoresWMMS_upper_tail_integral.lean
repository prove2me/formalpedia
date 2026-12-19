-- Prove2me | solution 1 for ChoresWMMS.upper_tail_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:11.488919+00:00
-- url     : https://prove2.me/submissions/755a68f1-095d-4f4b-9ebb-5c273d593ebe

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset MeasureTheory

namespace UTI

lemma anti (p : ℝ) : Antitone (fun z : ℝ => if z < p then (1:ℝ) else 0) := by
  intro a b hab
  by_cases h1 : b < p
  · have h2 : a < p := lt_of_le_of_lt hab h1
    simp [h1, h2]
  · simp only [if_neg h1]
    split_ifs <;> norm_num

lemma caseA (p x y : ℝ) (hxy : x ≤ y) (h1 : p ≤ x) :
    ∫ z in x..y, (if z < p then (1:ℝ) else 0) = 0 := by
  have : ∫ z in x..y, (if z < p then (1:ℝ) else 0) = ∫ z in x..y, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hxy] at hz
    rw [if_neg (by linarith [hz.1])]
  rw [this, intervalIntegral.integral_zero]

lemma caseB (p x y : ℝ) (hxy : x ≤ y) (h2 : y ≤ p) :
    ∫ z in x..y, (if z < p then (1:ℝ) else 0) = y - x := by
  have : ∫ z in x..y, (if z < p then (1:ℝ) else 0) = ∫ z in x..y, (1:ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ p := by
      rw [ae_iff]
      simpa using (measure_singleton p : (volume : Measure ℝ) {p} = 0)
    filter_upwards [hnull] with z hz hzI
    rw [Set.uIoc_of_le hxy] at hzI
    rw [if_pos (lt_of_le_of_ne (hzI.2.trans h2) hz)]
  rw [this, intervalIntegral.integral_const]
  simp

lemma one_le (p x y : ℝ) (hxy : x ≤ y) :
    ∫ z in x..y, (if z < p then (1:ℝ) else 0) = max (p - x) 0 - max (p - y) 0 := by
  by_cases h1 : p ≤ x
  · rw [caseA p x y hxy h1, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  push Not at h1
  by_cases h2 : y ≤ p
  · rw [caseB p x y hxy h2, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · push Not at h2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((anti p).intervalIntegrable (a := x) (b := p))
      ((anti p).intervalIntegrable (a := p) (b := y)),
      caseB p x p h1.le le_rfl, caseA p p y h2.le le_rfl,
      max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

lemma one (p x y : ℝ) :
    ∫ z in x..y, (if z < p then (1:ℝ) else 0) = max (p - x) 0 - max (p - y) 0 := by
  rcases le_total x y with hxy | hxy
  · exact one_le p x y hxy
  · rw [intervalIntegral.integral_symm, one_le p y x hxy]
    ring

end UTI

theorem solution {M : Type} [Fintype M] (p : M → ℝ) (x y : ℝ) :
    ∑ h, max (p h - x) 0 - ∑ h, max (p h - y) 0
      = ∫ z in x..y, ((univ.filter (fun h => z < p h)).card : ℝ) := by
  have hfun : (fun z => ((univ.filter (fun h => z < p h)).card : ℝ))
      = fun z => ∑ h, (if z < p h then (1:ℝ) else 0) := by
    funext z
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hfun, intervalIntegral.integral_finsetSum
    (fun h _ => (UTI.anti (p h)).intervalIntegrable), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h _ => (UTI.one (p h) x y).symm
