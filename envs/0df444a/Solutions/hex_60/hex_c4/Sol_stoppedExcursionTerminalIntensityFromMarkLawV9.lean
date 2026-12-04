-- Prove2me | solution 1 for stoppedExcursionTerminalIntensityFromMarkLawV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:16:34.201161+00:00
-- url     : https://prove2.me/submissions/f6709f64-83e0-4e9b-9b2e-c7cd9c468d94

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06 Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term) (q : ℝ) (hq : 0 ≤ q) (hSurv : SurvivalLaw P life q)
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hSome : MeasurableEmbedding (Option.some : ExcursionMarkV2 → Option ExcursionMarkV2))
    (hInf : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤}) :
    ∃ ν : Measure ExcursionMarkV2, ν Set.univ = ENNReal.ofReal q ∧
      ν {z | excursionLifetimeV2 z ≠ ⊤} = 0 ∧
      ∀ B : Set ExcursionMarkV2, MeasurableSet B →
        ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B} := by
  let M := Measure.map term P
  let ν := ENNReal.ofReal q • Measure.comap Option.some M
  have hEval (B : Set ExcursionMarkV2) (hB : MeasurableSet B) :
      ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B} := by
    rw [show ν = ENNReal.ofReal q • Measure.comap Option.some M from rfl,
      Measure.smul_apply,smul_eq_mul,hSome.comap_apply,
      show M = Measure.map term P from rfl,
      Measure.map_apply hTerm (hSome.measurableSet_image.mpr hB)]
    rfl
  have hNone : P {w | term w ∈ Option.some '' {z : ExcursionMarkV2 | excursionLifetimeV2 z ≠ ⊤}} = 0 := by
    have hh : ∀ᵐ w ∂P, w ∉ {w | term w ∈ Option.some '' {z : ExcursionMarkV2 | excursionLifetimeV2 z ≠ ⊤}} := by
      filter_upwards [hTerminal] with w hw
      rintro ⟨z,hz,he⟩
      by_cases hf : life w = ⊤
      · rw [if_pos hf] at hw
        cases he.trans hw
      · rw [if_neg hf] at hw
        obtain ⟨z',he',hl⟩ := hw
        exact hz ((Option.some.inj (he.trans he')).symm ▸ hl)
    have hn := ae_iff.mp hh
    have he : {w | ¬ w ∉ {v | term v ∈ Option.some '' {z : ExcursionMarkV2 | excursionLifetimeV2 z ≠ ⊤}}} =
        {w | term w ∈ Option.some '' {z : ExcursionMarkV2 | excursionLifetimeV2 z ≠ ⊤}} := by
      ext w
      simp
    rwa [he] at hn
  refine ⟨ν,?_,?_,hEval⟩
  · rw [hEval _ MeasurableSet.univ]
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have h0 : P {w | life w = ⊤} = 0 := by
        have hh : ∀ n : Nat, P {w | life w = ⊤} ≤ ENNReal.ofReal (Real.exp (-q*(n:ℝ))) := by
          intro n
          have hm : {w | life w = ⊤} ⊆ {w | ((n:NNReal):WithTop NNReal) < life w} := by
            intro w hw
            change life w = ⊤ at hw
            rw [show w ∈ {w | ((n:NNReal):WithTop NNReal) < life w} ↔
              (((n:NNReal):WithTop NNReal) < life w) from Iff.rfl,hw]
            exact WithTop.coe_lt_top _
          exact (measure_mono hm).trans_eq (by simpa using hSurv (n:NNReal))
        have hl : Tendsto (fun n : Nat => -q*(n:ℝ)) atTop atBot :=
          (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hq')).2 tendsto_natCast_atTop_atTop
        have he : Tendsto (fun n : Nat => ENNReal.ofReal (Real.exp (-q*(n:ℝ)))) atTop (nhds 0) := by
          simpa only [Function.comp_def,ENNReal.ofReal_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hl)
        exact le_antisymm (ge_of_tendsto he (Eventually.of_forall hh)) bot_le
      have hf : ∀ᵐ w ∂P, life w ≠ ⊤ := ae_iff.mpr (by simpa only [not_not] using h0)
      have h : ∀ᵐ w ∂P, w ∈ {w | term w ∈ Option.some '' (Set.univ : Set ExcursionMarkV2)} := by
        filter_upwards [hf,hTerminal] with w hw ht
        rw [if_neg hw] at ht
        obtain ⟨z,hz,_⟩ := ht
        exact ⟨z,Set.mem_univ _,hz.symm⟩
      let U : Set Ω := {w | term w ∈ Option.some '' (Set.univ : Set ExcursionMarkV2)}
      have hU : MeasurableSet U := hTerm (hSome.measurableSet_image.mpr MeasurableSet.univ)
      have hZ : P Uᶜ = 0 := ae_iff.mp h
      have hSum := measure_add_measure_compl (μ := P) hU
      rw [hZ,add_zero,measure_univ] at hSum
      change ENNReal.ofReal q * P U = _
      rw [hSum,mul_one]
  · have hS : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z ≠ ⊤} := hInf.compl
    rw [hEval _ hS,hNone,mul_zero]
