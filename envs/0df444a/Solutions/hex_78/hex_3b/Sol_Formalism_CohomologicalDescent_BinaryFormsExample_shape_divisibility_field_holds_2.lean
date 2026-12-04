-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.shape_divisibility_field_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:52.3613+00:00
-- url     : https://prove2.me/submissions/77e182fa-80f1-40da-a92c-1a7ffdd58284

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_b0.hex_10.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_shapes_holds
import Theorems.hex_76.hex_ef.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shape_eval_zero_holds
import Theorems.hex_63.hex_a5.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shape_coefficient_holds
import Theorems.hex_5f.hex_ea.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_eval_map_intCast
import Theorems.hex_e3.hex_4a.Thm_Formalism_CohomologicalDescent_Symmetrization_polynomial_evaluation_holds
import Theorems.hex_e2.hex_3d.Thm_Formalism_CohomologicalDescent_Symmetrization_shape_divisibility_holds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : ShapeDvdField := by
  intro O K _ _ _ p w i q lam2 hw
  refine ⟨fun tau htau => ?_, ?_, fun tau htau hn => ?_⟩
  · rw [shape_coefficient_holds K p i q lam2 tau ((mem_shapes_holds p w i q lam2 tau).1 htau).1, Polynomial.map_map,
      Subsingleton.elim ((algebraMap O K).comp (Int.castRingHom O)) (Int.castRingHom K)]
    exact Polynomial.map_dvd _ (shape_divisibility_holds p w i q lam2 hw tau htau).2.2
  · have := eval_map_intCast (A := O) (DnPoly p w i lam2) (w : ℤ)
    rw [polynomial_evaluation_holds] at this
    rw [← this]; simp
  · rw [shape_coefficient_holds K p i q lam2 tau htau]
    have h1 : LD.boxesOfContent lam2 tau (w : ℤ) ≠ 0 := fun h0 => hn ((mem_shapes_holds p w i q lam2 tau).2 ⟨htau, h0⟩)
    have h2 := eval_map_intCast (A := K) (shapePoly lam2 tau) (w : ℤ)
    rw [(shape_eval_zero_holds q lam2 tau w).2 h1] at h2
    simpa using h2
end Formalism.CohomologicalDescent.BinaryFormsExample
