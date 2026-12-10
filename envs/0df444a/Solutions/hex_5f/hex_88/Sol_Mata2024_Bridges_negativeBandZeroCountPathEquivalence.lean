-- Prove2me | solution 1 for Mata2024.Bridges.negativeBandZeroCountPathEquivalence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:14:08.298473+00:00
-- url     : https://prove2.me/submissions/f4418e3d-fd43-4ed0-bfdc-e1f14742b342

import Theorems.hex_23.hex_1f.Thm_Mata2024_Bridges_cadlagLeftLimitsMeasurable
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (T : ℝ≥0) (a : ℝ) (ha : a<0) :
    pathJumpMeasure (fun t (_ : Unit) => X t) (fun t (_ : Unit) => leftLim X t) ()
      (Ioc (0:ℝ) (T:ℝ) ×ˢ Iic a) = 0 ↔
      ∀ t ∈ Ioc (0:ℝ≥0) T, a < X t-leftLim X t := by
  obtain ⟨hmX,hmL⟩ := Mata2024.Bridges.cadlagLeftLimitsMeasurable X hX
  rw [Kyprianou.Ch04.pathJumpMeasureCountV1 _ _ _ hmX hmL _ (measurableSet_Ioc.prod measurableSet_Iic)]
  simp only [ENat.toENNReal_eq_zero,Set.encard_eq_zero,Set.eq_empty_iff_forall_notMem,mem_setOf_eq,mem_prod,mem_Ioc,mem_Iic]
  constructor
  · intro H t ht
    apply lt_of_not_ge
    intro hz
    have H' : X t-leftLim X t < 0 := hz.trans_lt ha
    exact H t ⟨ht.1,(sub_neg.mp H').ne,
      ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩,hz⟩
  · intro H t ht
    exact (H t ⟨by exact_mod_cast ht.2.2.1.1,by exact_mod_cast ht.2.2.1.2⟩).not_ge ht.2.2.2
