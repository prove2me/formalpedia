-- Prove2me | solution 1 for zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:48:01.758269+00:00
-- url     : https://prove2.me/submissions/614bca92-34c8-4766-a6e6-0374315e654c

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (hLife : Measurable life) (hs : SurvivalLaw P life 0)
    (ht : ∀ᵐ w ∂P, life w = ⊤ → term w = none) :
    ∀ᵐ w ∂P, life w = ⊤ ∧ term w = none := by
  have hall : ∀ n : Nat, ∀ᵐ w ∂P, (((n:NNReal):WithTop NNReal) < life w) := by
    intro n
    let S := {w | ((n:NNReal):WithTop NNReal) < life w}
    have hm : MeasurableSet S := hLife measurableSet_Ioi
    have hone : P S = 1 := by simpa [S] using hs (n:NNReal)
    exact ae_iff.mpr (by
      change P Sᶜ = 0
      rw [measure_compl hm (measure_ne_top _ _),hone,measure_univ,tsub_self])
  filter_upwards [ae_all_iff.mpr hall,ht] with w hw h
  have e : life w = ⊤ := by
    by_contra h'
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp h'
    obtain ⟨n,hn⟩ := exists_nat_ge u
    have hlt := hw n
    rw [← hu] at hlt
    exact (not_lt_of_ge hn) (WithTop.coe_lt_coe.mp hlt)
  exact ⟨e,h e⟩
