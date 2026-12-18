-- Prove2me | solution 1 for PriorAgnosticAgg.proposition_3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:28.97172+00:00
-- url     : https://prove2.me/submissions/4016ae14-3e4f-4ad0-a711-aae10ed1fbd0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
import Theorems.hex_7d.hex_87.Thm_PriorAgnosticAgg_binRegret_fAlpha_05168_known_le

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma fAlpha_isAggFn (α : ℝ) : IsAggFn (fAlpha α) := by
  intro x₁ hx₁ x₂ hx₂
  unfold fAlpha
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · have h1 : 0 ≤ ((1 - x₁) / x₁) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₁.2])
      (by linarith [hx₁.1])) _
    have h2 : 0 ≤ ((1 - x₂) / x₂) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₂.2])
      (by linarith [hx₂.1])) _
    have h3 : 0 ≤ ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α := mul_nonneg h1 h2
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith

lemma fAlpha_measurable (α : ℝ) : Measurable (Function.uncurry (fAlpha α)) := by
  unfold fAlpha Function.uncurry
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const ?_))
  · exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).union
      ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd)
  · fun_prop

lemma prior_mem (I : Instance.{u}) : I.law.real {p | p.1 = true} ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem prop35_main :
    Reg.{u} (fAlpha 0.5168) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((0.022599 : ℝ) : EReal) :=
  iSup₂_le fun I hI => EReal.coe_le_coe_iff.2 <|
    ci_regret_le_of_binRegret_le _ (fAlpha_isAggFn _) (fAlpha_measurable _) I hI.1 _
      fun _ hu₁ _ hv₁ _ hu₂ _ hv₂ => by
        rw [hI.2.1, hI.2.2]
        exact binRegret_fAlpha_05168_known_le _ _ _ _ _ (prior_mem I) hu₁ hv₁ hu₂ hv₂

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    Reg.{u} (fAlpha 0.5168) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((0.022599 : ℝ) : EReal) :=
  prop35_main
