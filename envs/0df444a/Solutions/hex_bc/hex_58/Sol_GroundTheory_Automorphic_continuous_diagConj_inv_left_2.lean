-- Prove2me | solution 2 for GroundTheory.Automorphic.continuous_diagConj_inv_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:54:00.462956+00:00
-- url     : https://prove2.me/submissions/4f2cb88f-8cec-43f4-b3a2-82326f07825b

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
theorem solution (u' : upperUnipotentSubgroup n 𝕜) :
    Continuous fun a : diagPosSubgroup n 𝕜 => diagConj a⁻¹ u' := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
