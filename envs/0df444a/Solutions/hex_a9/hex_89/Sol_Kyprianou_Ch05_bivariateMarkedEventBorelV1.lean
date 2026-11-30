-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateMarkedEventBorelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:43:48.410061+00:00
-- url     : https://prove2.me/submissions/2de3db4d-43ae-49fb-a6ca-1996d7204e6d

import Theorems.hex_39.hex_10.Thm_Kyprianou_Ch05_measurableUniversalMonotoneLeftEvaluationV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    (u : (NNReal → ℝ × ℝ) → ENNReal) (hu : Measurable u)
    (x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ∃ C : Set (NNReal → ℝ × ℝ), MeasurableSet C ∧
      ∀ f g : NNReal → ℝ, Monotone f → Monotone g →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, ContinuousWithinAt g (Ici t) t) →
        let W : NNReal → ℝ × ℝ := fun t => (f t,g t)
        let t := (u W).toNNReal
        (W ∈ C ↔ 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
          g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
          f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S) := by
  obtain ⟨R,hRm,hR⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  obtain ⟨L,hLm,hL⟩ := Kyprianou.Ch05.measurableUniversalMonotoneLeftEvaluationV1
  let X (w : NNReal → ℝ × ℝ) : NNReal → ℝ := fun s => (w s).1
  let Y (w : NNReal → ℝ × ℝ) : NNReal → ℝ := fun s => (w s).2
  let t (w : NNReal → ℝ × ℝ) := (u w).toNNReal
  have hX : Measurable X := measurable_pi_lambda _ fun s => measurable_fst.comp (measurable_pi_apply s)
  have hY : Measurable Y := measurable_pi_lambda _ fun s => measurable_snd.comp (measurable_pi_apply s)
  have ht : Measurable t := ENNReal.measurable_toNNReal.comp hu
  let RX (w : NNReal → ℝ × ℝ) := R (X w,t w)
  let RY (w : NNReal → ℝ × ℝ) := R (Y w,t w)
  let LX (w : NNReal → ℝ × ℝ) := L (X w,t w)
  let LY (w : NNReal → ℝ × ℝ) := L (Y w,t w)
  have hRX : Measurable RX := hRm.comp (hX.prodMk ht)
  have hRY : Measurable RY := hRm.comp (hY.prodMk ht)
  have hLX : Measurable LX := hLm.comp (hX.prodMk ht)
  have hLY : Measurable LY := hLm.comp (hY.prodMk ht)
  let C : Set (NNReal → ℝ × ℝ) := {w | 0 < t w ∧ RY w > x ∧ LY w ∈ Icc (0 : ℝ) x ∧
    RY w-x ∈ A ∧ x-LY w ∈ B ∧ RX w-LX w ∈ T ∧ LX w ∈ S}
  have hC : MeasurableSet C := (measurableSet_lt measurable_const ht).inter
    ((measurableSet_lt measurable_const hRY).inter ((measurableSet_Icc.preimage hLY).inter
    ((hA.preimage (hRY.sub_const x)).inter ((hB.preimage (hLY.const_sub x)).inter
      ((hT.preimage (hRX.sub hLX)).inter (hS.preimage hLX))))))
  refine ⟨C,hC,?_⟩
  intro f g hf hg hfr hgr
  dsimp only
  let W : NNReal → ℝ × ℝ := fun s => (f s,g s)
  by_cases hp : 0 < t W
  · have h1 : RX W = f (t W) := hR f hfr _
    have h2 : RY W = g (t W) := hR g hgr _
    have h3 : LX W = Function.leftLim f (t W) := hL f hf hfr _ hp
    have h4 : LY W = Function.leftLim g (t W) := hL g hg hgr _ hp
    change (W ∈ C ↔ 0 < t W ∧ _)
    simp only [C,Set.mem_ofPred_eq,h1,h2,h3,h4]
    rfl
  · change (W ∈ C ↔ 0 < t W ∧ _)
    simp [C,hp]
