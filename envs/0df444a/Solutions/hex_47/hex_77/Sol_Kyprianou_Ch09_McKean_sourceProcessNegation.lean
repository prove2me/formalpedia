-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceProcessNegation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T02:51:21.357314+00:00
-- url     : https://prove2.me/submissions/8fbd16e2-249c-4da8-aed2-c145220a6978

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Pointwise
set_option autoImplicit false

/-- Reflecting a Lévy process preserves the actual completed natural
filtration and exchanges its upper stopping problem with the unit-strike
McKean lower stopping problem. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hDomain : Exercise91Domain P ν X q e) :
    let Y := fun t w => -X t w
    SourceModel P Y F ∧ McKeanDomain P ν Y q e ∧
      (∀ R w, pathInfAt Y R w = -pathSupAt X R w) ∧
      (∀ x, exercise91Gain x = putGain 1 (-x)) ∧
      (∀ x, optionValue P F X exercise91Gain q x (fun _ => 0) =
        optionValue P F Y (putGain 1) q (-x) (fun _ => 0)) ∧
      (RegularAbove P X ↔ RegularBelow P Y) := by
  intro Y
  have hY : SourceModel P Y F := by
    refine ⟨⟨?_, hX.1.indep_increments.neg, ?_, ?_⟩, ?_, hX.2.2⟩
    · funext w
      simp [Y,hX.1.start_zero]
    · intro s t
      have h := (hX.1.stationary_increments s t).comp (u := fun x : ℝ => -x) measurable_neg
      have hEq (u v : ℝ≥0) : LevyFoundations.increment Y u v =
          (fun x : ℝ => -x) ∘ LevyFoundations.increment X u v := by
        funext w
        simp only [LevyFoundations.increment,Function.comp_apply,Y]
        ring
      rwa [← hEq, ← hEq] at h
    · filter_upwards [hX.1.cadlag_ae] with w hw
      intro t
      obtain ⟨l,hl⟩ := (hw t).2
      exact ⟨(hw t).1.neg, -l,hl.neg⟩
    · intro t
      rw [hX.2.1 t]
      have hEq (s : ℝ≥0) :
          MeasurableSpace.comap (Y s) inferInstance = MeasurableSpace.comap (X s) inferInstance := by
        apply le_antisymm <;> apply Measurable.comap_le
        · exact (comap_measurable (X s)).neg
        · have hm : Measurable[MeasurableSpace.comap (Y s) inferInstance] (fun w => -Y s w) :=
            (comap_measurable (Y s)).neg
          simpa only [Y, neg_neg] using hm
      simp only [PerfCorrMSQ.natFiltr,hEq]
  have hMc : McKeanDomain P ν Y q e := by
    refine ⟨hDomain.1, ?_⟩
    rcases hDomain.2 with hq | ⟨hq,hD⟩
    · exact Or.inl hq
    · refine Or.inr ⟨hq,?_⟩
      filter_upwards [hD] with w hw
      exact tendsto_neg_atBot_atTop.comp hw
  have hI (R : WithTop ℝ≥0) (w : Ω) : pathInfAt Y R w = -pathSupAt X R w := by
    unfold pathInfAt pathSupAt
    rw [← Real.sInf_neg]
    congr 1
    ext y
    change (∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ R ∧ -X t w = y) ↔ _
    rw [Set.mem_neg]
    constructor
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,by linarith⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,by linarith⟩
  have hG (x : ℝ) : exercise91Gain x = putGain 1 (-x) := by
    unfold exercise91Gain putGain
    by_cases hx : 0 ≤ x
    · have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      simp only [max_eq_left hx,max_eq_left (sub_nonneg.mpr h)]
    · have hx' := (lt_of_not_ge hx).le
      have h := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx')
      simp only [max_eq_right hx', neg_zero, Real.exp_zero, sub_self,
        max_eq_right (sub_nonpos.mpr h)]
  refine ⟨hY,hMc,hI,hG,?_,?_⟩
  · intro x
    unfold optionValue
    congr 1
    ext z
    apply exists_congr
    intro τ
    have he : stoppedGain X exercise91Gain q x (fun _ => 0) τ =
        stoppedGain Y (putGain 1) q (-x) (fun _ => 0) τ := by
      funext w
      unfold stoppedGain
      induction τ w using WithTop.recTopCoe with
      | top => rfl
      | coe t => simp only [Y, ← neg_add,← hG]
    rw [he]
  · unfold RegularAbove RegularBelow
    constructor <;> intro h <;> filter_upwards [h] with w hw <;> intro ε hε
    · obtain ⟨t,ht,hεt,hPos⟩ := hw ε hε
      exact ⟨t, ht,hεt, neg_lt_zero.mpr hPos⟩
    · obtain ⟨t,ht,hεt,hNeg⟩ := hw ε hε
      exact ⟨t,ht,hεt,neg_lt_zero.mp hNeg⟩
