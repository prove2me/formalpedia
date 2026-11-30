-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_measurable_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:48:50.969777+00:00
-- url     : https://prove2.me/submissions/a884bd55-b878-4242-8d88-4a184df7b7c7

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
import Theorems.hex_c0.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_cont_mt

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
theorem _root_.solution (A : ℝ) : Measurable (bcPow (k := k) (r := r) A) := ENNReal.measurable_ofReal.comp (bc_gN_cont_mt.measurable.pow_const (-A))
end ReciprocityTheory.ChartRestriction.DS.Mult1
