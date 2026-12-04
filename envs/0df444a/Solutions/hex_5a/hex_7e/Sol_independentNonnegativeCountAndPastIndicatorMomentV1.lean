-- Prove2me | solution 1 for independentNonnegativeCountAndPastIndicatorMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:08:18.16966+00:00
-- url     : https://prove2.me/submissions/1cb8a52f-9909-4c15-b81c-9b65a99b9704

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (N : Ω → ENNReal) (A : Set Ω) (hN : Measurable N) (hA : MeasurableSet A)
    (hi : IndepFun N (A.indicator (fun _ => (1 : ENNReal))) P) :
    (∫⁻ w, N w * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      (∫⁻ w, N w ∂P) * P A := by
  let g : Ω → ENNReal := A.indicator (fun _ => (1 : ENNReal))
  let f : ENNReal × ENNReal → ENNReal := fun z => z.1 * z.2
  have hg : Measurable g := measurable_const.indicator hA
  have hf : Measurable f := measurable_fst.mul measurable_snd
  have he := IndepFun.map_prod_eq_prod_map_map hN.aemeasurable hg.aemeasurable hi
  have hint : ∀ (a : ENNReal), (∫⁻ b, a * b ∂P.map g) = a * ∫⁻ b, b ∂P.map g :=
    fun a => lintegral_const_mul a measurable_id
  calc
    (∫⁻ w, N w * g w ∂P) =
      (∫⁻ z, f z ∂P.map (fun w => (N w,g w))) := (lintegral_map hf (hN.prodMk hg)).symm
    _ = ∫⁻ z, f z ∂(P.map N).prod (P.map g) := by rw [he]
    _ = ∫⁻ a, ∫⁻ b, a * b ∂P.map g ∂P.map N := lintegral_prod f hf.aemeasurable
    _ = (∫⁻ a, a ∂P.map N) * ∫⁻ b, b ∂P.map g := by
      simp_rw [hint]
      exact lintegral_mul_const _ measurable_id
    _ = (∫⁻ w, N w ∂P) * P A := by
      rw [lintegral_map (show Measurable (fun a : ENNReal => a) from measurable_id) hN,
        lintegral_map (show Measurable (fun a : ENNReal => a) from measurable_id) hg]
      congr 1
      exact lintegral_indicator_one hA

