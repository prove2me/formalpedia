-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.cont_sand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:01.928608+00:00
-- url     : https://prove2.me/submissions/7259efa2-5350-46fc-94fb-4e177d745311

import Mathlib
import Definitions.hex_de.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BigCellCommuteFrameElement
import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
variable {k r : ℕ}
theorem solution (A B : Mat k r) : Continuous (sandM (k := k) (r := r) A B) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
