-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_horizonLaw_topNull
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T21:42:30.90827+00:00
-- url     : https://prove2.me/submissions/efa66c4d-e336-402c-9849-a6362956565e

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ν {η | e η = ⊤} = 0 := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  have hsurv : ∀ t : ℝ≥0, ν {η | (t : WithTop ℝ≥0) < e η} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) := by
    rcases hExp with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 (ne_of_gt hq)
    · exact h
  have hsub : ∀ t : ℝ≥0, {η | e η = ⊤} ⊆ {η | (t : WithTop ℝ≥0) < e η} := by
    intro t η hη
    simp only [Set.mem_setOf_eq] at hη ⊢
    rw [hη]
    exact WithTop.coe_lt_top t
  have hle : ∀ t : ℝ≥0, ν {η | e η = ⊤} ≤
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) := by
    intro t
    rw [← hsurv t]
    exact measure_mono (hsub t)
  by_contra hc
  have hc_top : ν {η | e η = ⊤} ≠ ⊤ := by
    have h1 : ν {η | e η = ⊤} ≤ ν Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hc_pos : 0 < (ν {η | e η = ⊤}).toReal := ENNReal.toReal_pos hc hc_top
  have htend : Filter.Tendsto (fun T : ℝ => Real.exp (-q * T)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun T : ℝ => -(q * T)) Filter.atTop Filter.atBot :=
      tendsto_neg_atTop_atBot.comp ((Filter.Tendsto.atTop_mul_const hq tendsto_id).congr (fun T => mul_comm T q))
    have h2 := Real.tendsto_exp_atBot.comp h1
    exact h2.congr (fun T => by simp only [Function.comp_apply, neg_mul])
  obtain ⟨T, hT0, hTlt⟩ : ∃ T : ℝ, 0 ≤ T ∧
      Real.exp (-q * T) < (ν {η | e η = ⊤}).toReal := by
    have hev : ∀ᶠ T in Filter.atTop, Real.exp (-q * T) < (ν {η | e η = ⊤}).toReal :=
      htend.eventually (eventually_lt_nhds hc_pos)
    obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨T, hT.2, hT.1⟩
  have hleT := hle ⟨T, hT0⟩
  have hfin : (ν {η | e η = ⊤}).toReal ≤ Real.exp (-q * T) := by
    have h2 : (ν {η | e η = ⊤}).toReal ≤
        (ENNReal.ofReal (Real.exp (-q * T))).toReal :=
      (ENNReal.toReal_le_toReal hc_top ENNReal.ofReal_ne_top).mpr hleT
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h2
  exact absurd (lt_of_lt_of_le hTlt hfin) (lt_irrefl _)
