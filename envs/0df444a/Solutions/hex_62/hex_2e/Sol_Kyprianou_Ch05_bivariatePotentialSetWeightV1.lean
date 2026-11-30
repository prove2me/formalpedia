-- Prove2me | solution 1 for Kyprianou.Ch05.bivariatePotentialSetWeightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:35.968326+00:00
-- url     : https://prove2.me/submissions/0e24eee9-b412-4052-a6b6-4b657e716633

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi U : Measure (ℝ × ℝ))
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (hU : Kyprianou.Ch05.IsBivariateKilledPotential P X Y death U)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    U B = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t)) *
      P {w : Ω | (X t.toNNReal w,Y t.toNNReal w) ∈ B} ∂volume := by
  rcases h with ⟨_,_,_,_,_,_,_,hSurv,hIndep,_,_,_⟩
  rw [hU B hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hi : IndepFun death (fun w s => (X s w,Y s w)) P := hIndep
  have hj := hi.comp measurable_id (measurable_pi_apply t.toNNReal)
  have he := hj.measure_inter_preimage_eq_mul (Ioi (t.toNNReal : WithTop NNReal)) B
    measurableSet_Ioi hB
  have hs := hSurv t.toNNReal
  rw [Real.coe_toNNReal t ht] at hs
  change P {w : Ω | (t.toNNReal : WithTop NNReal) < death w ∧
      (X t.toNNReal w,Y t.toNNReal w) ∈ B} = _ at he
  refine he.trans ?_
  change P {w : Ω | (t.toNNReal : WithTop NNReal) < death w} *
    P {w : Ω | (X t.toNNReal w,Y t.toNNReal w) ∈ B} = _
  rw [hs]
