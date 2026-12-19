-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_fAlpha_zero_eq_quarter
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:34:04.532745+00:00
-- url     : https://prove2.me/submissions/6b8d51cb-f985-4b14-b3ae-639f173f97a2

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
import Theorems.hex_a1.hex_98.Thm_PriorAgnosticAgg_binRegret_fAlpha_zero_sup
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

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

lemma Reg_le_quarter (P : Instance.{u} → Prop) (hP : ∀ I, P I → I.IsCI) :
    Reg.{u} (fAlpha 0) P ≤ ((1 / 4 : ℝ) : EReal) :=
  iSup₂_le fun I hI => EReal.coe_le_coe_iff.2 <|
    ci_regret_le_of_binRegret_le _ (fAlpha_isAggFn _) (fAlpha_measurable _) I (hP I hI) _
      fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ =>
        binRegret_fAlpha_zero_sup.1 _ _ _ _ _ _ _ ⟨I.hθ.1, le_trans I.hθ.2.1 I.hθ.2.2⟩
          ⟨le_trans I.hθ.1 I.hθ.2.1, I.hθ.2.2⟩ (prior_mem I) hu₁ hv₁ hu₂ hv₂

lemma Reg_ge_quarter (P : Instance.{u} → Prop)
    (hP : ∀ I : Instance.{u}, (I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals) → P I) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} (fAlpha 0) P := by
  have key : ∀ ε : ℝ, 0 < ε → ((1 / 4 - ε : ℝ) : EReal) ≤ Reg.{u} (fAlpha 0) P := by
    intro ε hε
    obtain ⟨u, hu, hlt⟩ := binRegret_fAlpha_zero_sup.2 ε hε
    have hu' : 1 - u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := binRegret_le_Reg_two (fAlpha 0) 0 1 ⟨le_refl _, zero_le_one, le_refl _⟩ (1 / 2) u (1 - u)
      u (1 - u) ⟨by norm_num, by norm_num⟩ hu hu' hu hu'
    refine le_trans (EReal.coe_le_coe_iff.2 hlt.le) (le_trans h ?_)
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : P J) =>
      ((regret (fAlpha 0) J : ℝ) : EReal)) I (hP I hI)
  by_contra hcon
  push Not at hcon
  have hbot : Reg.{u} (fAlpha 0) P ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (key 1 one_pos)
  have htop : Reg.{u} (fAlpha 0) P ≠ ⊤ := ne_top_of_lt hcon
  set r := (Reg.{u} (fAlpha 0) P).toReal with hr
  have hRe : Reg.{u} (fAlpha 0) P = ((r : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hRe, EReal.coe_lt_coe_iff] at hcon
  have := key ((1 / 4 - r) / 2) (by linarith)
  rw [hRe, EReal.coe_le_coe_iff] at this
  linarith

theorem Reg_fAlpha_zero_eq_quarter :
    RegCI.{u} (fAlpha 0) = ((1 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fAlpha 0) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) :=
  ⟨le_antisymm (Reg_le_quarter _ fun _ h => h) (Reg_ge_quarter _ fun _ h => h.1),
   le_antisymm (Reg_le_quarter _ fun _ h => h.1) (Reg_ge_quarter _ fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegCI.{u} (fAlpha 0) = ((1 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fAlpha 0) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) :=
  PriorAgnosticAgg.Reg_fAlpha_zero_eq_quarter
