-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.continuous_torusMono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:28.054381+00:00
-- url     : https://prove2.me/submissions/8217ca29-1917-4e52-a356-e0f007942533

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
theorem solution {ι : Type} [Fintype ι] (s : ι →₀ ℕ) :
    Continuous (fun θ : ι → ℝ => torusMono θ s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold torusMono; first | fun_prop | continuity | measurability | simp_all | aesop)
