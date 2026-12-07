-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.conditioned_discount_at_product_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:46:20.025519+00:00
-- url     : https://prove2.me/submissions/79762c50-93ac-4ffb-9962-955851802729

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_45.hex_05.Thm_Kyprianou_Ch10_Bridges_levy_conditioned_test_integral
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_84.hex_6f.Thm_AvramDividend_Classical_chat04_exponential_clock_killed_reward_tonelli

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (x : Time) (q : ℝ) (hq : 0 < q)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C)
    (f : ℝ → Mass) (hf : Measurable f) :
    let S : Set (Ω × ℝ) := {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
    let g : Ω × ℝ → Mass := fun p =>
      ENNReal.ofReal (X.path (Real.toNNReal p.2) p.1/(x : ℝ)) * f (X.path (Real.toNNReal p.2) p.1)
    (∫⁻ p, S.indicator g p ∂(X.law (x : ℝ)).prod (expMeasure q)) =
    ∫⁻ t in Ici (0 : ℝ), (ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-(q*t)))) *
      (∫⁻ w, f (X.path (Real.toNNReal t) w) ∂C.tilted) ∂volume := by
  dsimp only
  let S : Set (Ω × ℝ) := {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
  let Z : Ω × ℝ → ℝ := fun p => X.path (Real.toNNReal p.2) p.1
  let g : Ω × ℝ → Mass := fun p => ENNReal.ofReal (Z p/(x : ℝ)) * f (Z p)
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  have hS : MeasurableSet S := measurableSet_lt
    (ENNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp measurable_snd))
    ((Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX).comp measurable_fst)
  have hZ : Measurable Z :=
    hJ.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (hZ.div_const _)).mul (hf.comp hZ)
  change (∫⁻ p, S.indicator g p ∂P.prod (expMeasure q)) = _
  rw [AvramDividend.Classical.chat04_exponential_clock_killed_reward_tonelli P q hq S hS g hg,
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with t ht0
  by_cases ht : 0 ≤ t
  · have Ht : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht),exponentialPDF_of_nonneg ht]
    have hn : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr Ht
    rw [Kyprianou.Ch10.Bridges.levy_conditioned_test_integral X hX x _ hn C hC f hf]
    have hInner : (∫⁻ w, S.indicator g (w,t) ∂P) =
        ∫⁻ w, (if (Real.toNNReal t : Mass) < Levy.firstStrictNegative X.path w
          then ENNReal.ofReal (X.path (Real.toNNReal t) w/(x : ℝ)) else 0) *
          f (X.path (Real.toNNReal t) w) ∂P := by
      apply lintegral_congr
      intro w
      by_cases hw : (w,t) ∈ S
      · simp only [indicator_of_mem hw,g,Z,if_pos (show (Real.toNNReal t : Mass) < _ from hw)]
      · simp only [indicator_of_notMem hw,if_neg (show ¬ (Real.toNNReal t : Mass) < _ from hw),zero_mul]
    rw [hInner,ENNReal.ofReal_mul hq.le]
  · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht),
      exponentialPDF_of_neg (not_le.mp ht),zero_mul]
