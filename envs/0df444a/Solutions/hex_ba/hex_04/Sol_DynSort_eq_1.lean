-- Prove2me | solution 1 for DynSort.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:51:36.275563+00:00
-- url     : https://prove2.me/submissions/d8ca9ac7-652b-41b8-99ee-032e31e83081

import Mathlib
import Definitions.hex_ce.hex_1e.Def_DynSort_cost
import Definitions.hex_98.hex_60.Def_DynSort_cross

set_option autoImplicit false

namespace DS1
open DynSort MeasureTheory

/-- The crossing indicator of one adjacent pair. -/
noncomputable def g (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  Set.indicator (Set.Ico (min p.1 p.2) (max p.1 p.2)) (fun _ => (1 : ℝ)) z

lemma g_eq (p : ℝ × ℝ) (z : ℝ) :
    g p z = if (z < p.1) ≠ (z < p.2) then 1 else 0 := by
  unfold g
  rw [Set.indicator_apply]
  simp only [Set.mem_Ico, min_le_iff, lt_max_iff]
  by_cases h1 : z < p.1 <;> by_cases h2 : z < p.2
  · rw [if_neg (by intro h; rcases h with ⟨h3 | h3, _⟩ <;> linarith)]
    simp [h1, h2]
  · rw [if_pos ⟨Or.inr (by linarith), Or.inl h1⟩]
    simp [h1, h2]
  · rw [if_pos ⟨Or.inl (by linarith), Or.inr h2⟩]
    simp [h1, h2]
  · rw [if_neg (by intro h; rcases h with ⟨_, h3 | h3⟩ <;> linarith)]
    simp [h1, h2]

lemma len_filter (L : List (ℝ × ℝ)) (z : ℝ) :
    ((L.filter (fun p => decide ((z < p.1) ≠ (z < p.2)))).length : ℝ) =
      (L.map (fun p => g p z)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, g_eq]
    by_cases h : (z < p.1) ≠ (z < p.2)
    · rw [if_pos (by simpa using h), if_pos h, List.length_cons]
      push_cast; rw [ih]; ring
    · rw [if_neg (by simpa using h), if_neg h, ih]; ring

lemma g_int (p : ℝ × ℝ) : Integrable (g p) ∧ ∫ z, g p z = |p.2 - p.1| := by
  refine ⟨?_, ?_⟩
  · unfold g
    exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  · unfold g
    rw [integral_indicator_const _ measurableSet_Ico]
    simp only [smul_eq_mul, mul_one]
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by
      have := min_le_max (a := p.1) (b := p.2); linarith), max_sub_min_eq_abs', abs_sub_comm]

lemma sum_int (L : List (ℝ × ℝ)) :
    Integrable (fun z => (L.map (fun p => g p z)).sum) ∧
      ∫ z, (L.map (fun p => g p z)).sum = (L.map (fun p => |p.2 - p.1|)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hi, he⟩ := g_int p
    refine ⟨hi.add ih.1, ?_⟩
    rw [integral_add hi ih.1, he, ih.2]

end DS1

open DynSort in
theorem solution (S : List ℝ) :
    MeasureTheory.Integrable (fun z : ℝ => (cross z S : ℝ)) ∧
      cost S = ∫ z : ℝ, (cross z S : ℝ) := by
  have hfun : (fun z : ℝ => (cross z S : ℝ)) =
      fun z => ((S.zip S.tail).map (fun p => DS1.g p z)).sum := by
    funext z
    exact DS1.len_filter _ z
  obtain ⟨hi, he⟩ := DS1.sum_int (S.zip S.tail)
  rw [hfun]
  exact ⟨hi, by rw [he]; rfl⟩

#print axioms solution
