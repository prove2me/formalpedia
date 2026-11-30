-- Prove2me | solution 1 for Kyprianou.Ch05.largeOvershootKernelUpperV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:18:53.210512+00:00
-- url     : https://prove2.me/submissions/973d464c-d15f-4a6f-affd-037cd6070d0a

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Positive overshoot tail kernel is bounded by potential mass times Levy tail. -/
theorem solution (U Pi : Measure Real) (x r : Real) :
    jumpPotentialKernel U Pi x (Ioi r) (Icc 0 x) ≤ U (Icc 0 x)*Pi (Ioi r) := by
  classical
  unfold jumpPotentialKernel
  calc
    _ ≤ ∫⁻ v in Icc (0 : Real) x, Pi (Ioi r) ∂U := by
      apply setLIntegral_mono' measurableSet_Icc
      intro v hv
      calc
        _ ≤ ∫⁻ z in Ioi (x-v), (Ioi r).indicator (fun _ => (1 : ENNReal)) z ∂Pi := by
          apply lintegral_mono
          intro z
          dsimp only
          by_cases h : z-(x-v) ∈ Ioi r ∧ x-v ∈ Icc 0 x
          · rw [if_pos h]
            rw [indicator_of_mem (show z ∈ Ioi r by
              change r < z
              have hh : r < z-(x-v) := h.1
              linarith [hv.2])]
          · rw [if_neg h]
            exact zero_le
        _ ≤ Pi (Ioi r) := by
          rw [lintegral_indicator measurableSet_Ioi,setLIntegral_one]
          exact Measure.restrict_le_self (Ioi r)
    _ = _ := by rw [setLIntegral_const,mul_comm]
