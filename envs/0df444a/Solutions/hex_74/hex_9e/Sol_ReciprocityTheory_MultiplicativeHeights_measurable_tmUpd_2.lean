-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.measurable_tmUpd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:27.554552+00:00
-- url     : https://prove2.me/submissions/cfe68ca9-2330-43aa-8281-feffefe8f191

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_06.hex_a7.Def_ReciprocityTheory_SemistableReduction_TorusMeanA
import Definitions.hex_9a.hex_64.Def_ReciprocityTheory_SemistableReduction_TorusMeanB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (i : ι) : Measurable (tmUpd i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold tmUpd; first | fun_prop | continuity | measurability | simp_all | aesop)
