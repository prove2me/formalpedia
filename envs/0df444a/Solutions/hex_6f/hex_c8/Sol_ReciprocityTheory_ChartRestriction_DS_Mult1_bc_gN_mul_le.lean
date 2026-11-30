-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_gN_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:37.810863+00:00
-- url     : https://prove2.me/submissions/60ff3f68-53f9-4678-9b77-fb28f1f9219f

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
import Theorems.hex_17.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_eq_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (a b : Mat k r) : gN (a * b) ≤ gN a * gN b := by
  rw [bc_gN_eq_frob, bc_gN_eq_frob, bc_gN_eq_frob]
  exact Matrix.frobenius_norm_mul a b
end ReciprocityTheory.ChartRestriction.DS.Mult1
