-- Prove2me | solution 1 for PriorAgnosticAgg.fPre_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:37:39.324802+00:00
-- url     : https://prove2.me/submissions/f082c7b6-2e2d-439f-b446-2a49034d0d60

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma wavg_mem {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : (a * x + b * y) / (a + b) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)) (by linarith)
  · rw [div_le_one (by linarith)]; nlinarith [hx.2, hy.2]

lemma precision_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < precision x := by
  unfold precision; exact div_pos one_pos (mul_pos h0 (by linarith))

lemma fPre_isAggFn : IsAggFn fPre := by
  intro x₁ hx₁ x₂ hx₂
  unfold fPre
  split_ifs with h1 h2 h3
  · norm_num
  · norm_num
  · norm_num
  · push_neg at h2 h3
    exact wavg_mem (precision_pos h2.1 h3.1) (precision_pos h2.2 h3.2) hx₁ hx₂
  · push_neg at h2 h3
    exact wavg_mem (Real.sqrt_pos.2 (precision_pos h2.1 h3.1))
      (Real.sqrt_pos.2 (precision_pos h2.2 h3.2)) hx₁ hx₂

lemma fPre_measurable : Measurable (Function.uncurry fPre) := by
  unfold fPre Function.uncurry precision
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const (Measurable.ite ?_ ?_ ?_)))
  · exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).union
      ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd)
  · exact measurableSet_le (by fun_prop) measurable_const
  · fun_prop
  · fun_prop

lemma fPre_symm (x y : ℝ) : fPre x y = fPre y x := by
  unfold fPre
  rw [abs_sub_comm x y]
  split_ifs <;> first | rfl | ring1 | (exfalso; tauto)

lemma fPre_diag (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : fPre x x = x := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0; unfold fPre; norm_num
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · subst h1; unfold fPre; norm_num
  have hp := precision_pos h0 h1
  unfold fPre
  rw [if_neg (by push_neg; constructor <;> intro <;> linarith),
    if_neg (by push_neg; exact ⟨h0, h0⟩), if_neg (by push_neg; exact ⟨h1, h1⟩),
    if_pos (by simp; norm_num)]
  field_simp

theorem fPre_properties :
    IsAggFn fPre ∧ Measurable (Function.uncurry fPre) ∧ (∀ x y : ℝ, fPre x y = fPre y x) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, fPre x x = x) :=
  ⟨fPre_isAggFn, fPre_measurable, fPre_symm, fPre_diag⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    IsAggFn fPre ∧ Measurable (Function.uncurry fPre) ∧ (∀ x y : ℝ, fPre x y = fPre y x) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, fPre x x = x) :=
  PriorAgnosticAgg.fPre_properties
