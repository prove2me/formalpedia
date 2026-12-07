-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.continuous_torusPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:02.676153+00:00
-- url     : https://prove2.me/submissions/7f6cb7b7-409f-451b-87e1-c48eb56880d2

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_1a.hex_81.Def_ReciprocityTheory_SemistableReduction_TorusLexB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.TorusLexOrder
open MeasureTheory ComplexConjugate
theorem solution {ι : Type} : Continuous (fun θ : ι → ℝ => torusPoint θ) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
