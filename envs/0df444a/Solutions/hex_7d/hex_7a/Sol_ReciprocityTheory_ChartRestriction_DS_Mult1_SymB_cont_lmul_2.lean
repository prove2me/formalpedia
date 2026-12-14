-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.cont_lmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:57.435373+00:00
-- url     : https://prove2.me/submissions/66cc73a6-97a2-45e9-bdec-b62fcaa83f0f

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
theorem solution (a : Mat k r) : Continuous (lmulM (k := k) (r := r) a) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
