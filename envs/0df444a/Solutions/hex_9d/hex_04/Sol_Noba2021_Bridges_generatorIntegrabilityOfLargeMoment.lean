-- Prove2me | solution 1 for Noba2021.Bridges.generatorIntegrabilityOfLargeMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:30:32.51179+00:00
-- url     : https://prove2.me/submissions/dd48ebb2-0f6f-47c3-83de-cc52640cea5a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_6e.hex_1c.Thm_Noba2021_Bridges_linearJumpRemainder
import Theorems.hex_e9.hex_8f.Thm_Noba2021_Bridges_quadraticJumpRemainder
import Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
import Theorems.hex_82.hex_a7.Thm_Noba2021_Bridges_localToGlobalJumpIntegrability
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (f d e : ℝ → ℝ)
    (hf : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e)
    (hlarge : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν) :
    ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν := by
  intro x hx
  have hn : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  have hm (r : ℝ) : MeasurableSet {z : ℝ | |z| < r} :=
    measurableSet_lt measurable_abs measurable_const
  by_cases h : BV M
  · obtain ⟨r,C,hr,hr1,_,hb⟩ := Noba2021.Bridges.linearJumpRemainder f d hf x hx
    have hg := (Noba2021.Bridges.smallJumpVariationCriterion M.ν hn).mp h.2
    have hs : IntegrableOn (fun z : ℝ => C * |z|) {z : ℝ | |z| < r} M.ν := by
      refine ((hg.const_mul C).restrict).congr ?_
      filter_upwards [ae_restrict_mem (hm r)] with z hz
      change C * min 1 |z| = C * |z|
      rw [min_eq_right (hz.le.trans hr1)]
    exact Noba2021.Bridges.localToGlobalJumpIntegrability M.ν hn f d hf x r hr hr1 _ hs hb hlarge
  · obtain ⟨r,C,hr,hr1,_,hb⟩ := Noba2021.Bridges.quadraticJumpRemainder f d e (h2 h) x hx
    have hm' : Measurable (fun z : ℝ => min 1 (z ^ 2)) := by fun_prop
    have hg : Integrable (fun z : ℝ => min 1 (z ^ 2)) M.ν :=
      ⟨hm'.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall (fun z => le_min zero_le_one (sq_nonneg z)))).mpr hn.2⟩
    have hs : IntegrableOn (fun z : ℝ => C * z ^ 2) {z : ℝ | |z| < r} M.ν := by
      refine ((hg.const_mul C).restrict).congr ?_
      filter_upwards [ae_restrict_mem (hm r)] with z hz
      change C * min 1 (z ^ 2) = C * z ^ 2
      have hh : z ^ 2 ≤ 1 := by
        have h1 := (abs_lt.mp (hz.trans_le hr1)).1
        have h2 := (abs_lt.mp (hz.trans_le hr1)).2
        nlinarith
      rw [min_eq_right hh]
    exact Noba2021.Bridges.localToGlobalJumpIntegrability M.ν hn f d hf x r hr hr1 _ hs hb hlarge
