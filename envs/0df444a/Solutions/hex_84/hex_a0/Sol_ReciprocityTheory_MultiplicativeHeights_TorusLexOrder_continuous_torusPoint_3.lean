-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.continuous_torusPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:58.040487+00:00
-- url     : https://prove2.me/submissions/31f878f0-ee1f-4f5a-b9b3-48fd305fa2af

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold torusPoint; first | fun_prop | continuity | measurability | simp_all | aesop)
