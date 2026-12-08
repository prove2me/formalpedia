-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.continuous_psiM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:50.85349+00:00
-- url     : https://prove2.me/submissions/dd357ca4-09fa-4b5e-a172-56a7a8ea3c31

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
theorem solution (k r : ℕ) : Continuous (psiM k r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold psiM; first | fun_prop | continuity | measurability | simp_all | aesop)
