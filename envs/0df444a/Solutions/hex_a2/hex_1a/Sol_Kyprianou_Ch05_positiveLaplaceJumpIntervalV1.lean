-- Prove2me | solution 1 for Kyprianou.Ch05.positiveLaplaceJumpIntervalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:58:08.874904+00:00
-- url     : https://prove2.me/submissions/82a18074-2d55-415e-bc65-978935762f99

import Theorems.hex_79.hex_8b.Thm_Kyprianou_Ch05_positiveLaplaceIcoIntervalV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Integrating a jump crossing indicator over strictly positive levels gives the exponential interval integral, which factorises into the pre-jump discount and the jump exponential deficit. -/
theorem solution
    (θ v z : ℝ) (hθ : 0 < θ) (hv : 0 < v) (hz : 0 < z) :
    (∫⁻ x in Ioi (0 : ℝ), (if 0 ≤ v ∧ v ≤ x ∧ x < v+z
      then (1 : ENNReal) else 0) * ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal (Real.exp (-θ*v)) *
        ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) := by
  classical
  have he : (fun x : ℝ => (if 0 ≤ v ∧ v ≤ x ∧ x < v+z
      then (1 : ENNReal) else 0) * ENNReal.ofReal (Real.exp (-θ*x))) =
      (Ico v (v+z)).indicator (fun x => ENNReal.ofReal (Real.exp (-θ*x))) := by
    funext x
    by_cases hx : x ∈ Ico v (v+z)
    · rw [Set.indicator_of_mem hx,if_pos ⟨hv.le,hx.1,hx.2⟩,one_mul]
    · rw [Set.indicator_of_notMem hx,if_neg (fun h => hx ⟨h.2.1,h.2.2⟩),zero_mul]
  rw [he,lintegral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico]
  have hsub : Ico v (v+z) ⊆ Ioi (0 : ℝ) := fun x hx => hv.trans_le hx.1
  rw [inter_eq_left.mpr hsub,positiveLaplaceIcoIntervalV1 θ v (v+z) hθ (le_add_of_nonneg_right hz.le)]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [show -θ*(v+z) = -θ*v+(-θ*z) by ring,Real.exp_add]
  ring
