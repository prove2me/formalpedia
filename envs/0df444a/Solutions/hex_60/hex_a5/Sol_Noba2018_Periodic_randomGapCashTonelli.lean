-- Prove2me | solution 1 for Noba2018.Periodic.randomGapCashTonelli
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:05:17.689631+00:00
-- url     : https://prove2.me/submissions/1259937d-be5c-4112-b5a2-f77df92727ad

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (B T w : ℕ → Ω → ℝ)
    (hB : ∀ n, Measurable (B n)) (hT : ∀ n, Measurable (T n))
    (hw : ∀ n, Measurable (w n)) (hw0 : ∀ n ω, 0 ≤ w n ω) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (w n ω*(T n ω-B n ω)) ∂P) =
      ∫⁻ t : ℝ, ∫⁻ ω, ∑' n : ℕ,
        if B n ω ≤ t ∧ t < T n ω then ENNReal.ofReal (w n ω) else 0 ∂P := by
  let G : Ω → ℝ → ℝ≥0∞ := fun ω t => ∑' n : ℕ,
    if B n ω ≤ t ∧ t < T n ω then ENNReal.ofReal (w n ω) else 0
  have hMG : Measurable (Function.uncurry G) := by
    refine Measurable.ennreal_tsum fun n => ?_
    have hset : MeasurableSet {z : Ω×ℝ | B n z.1 ≤ z.2 ∧ z.2 < T n z.1} :=
      (measurableSet_le ((hB n).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hT n).comp measurable_fst))
    exact (((hw n).comp measurable_fst).ennreal_ofReal).ite hset measurable_const
  have hstep (ω : Ω) : (∑' n : ℕ, ENNReal.ofReal (w n ω*(T n ω-B n ω))) =
      ∫⁻ t : ℝ, G ω t := by
    unfold G
    have hinterval (n : ℕ) :
        Measurable (fun t : ℝ => if B n ω ≤ t ∧ t < T n ω
          then ENNReal.ofReal (w n ω) else 0) := by
      have hS : MeasurableSet {t : ℝ | B n ω ≤ t ∧ t < T n ω} := measurableSet_Ico
      exact measurable_const.ite hS measurable_const
    rw [lintegral_tsum (fun n => (hinterval n).aemeasurable)]
    congr 1
    ext1 n
    have H : (fun t : ℝ => if B n ω ≤ t ∧ t < T n ω then ENNReal.ofReal (w n ω) else 0) =
        (Ico (B n ω) (T n ω)).indicator (fun _ => ENNReal.ofReal (w n ω)) := by
      funext t
      simp only [Set.indicator,mem_Ico]
    rw [H,lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico,
      ENNReal.ofReal_mul (hw0 n ω)]
  calc
    _ = ∫⁻ ω, ∫⁻ t : ℝ, G ω t ∂volume ∂P := lintegral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = _ := lintegral_lintegral_swap hMG.aemeasurable

#print axioms solution
