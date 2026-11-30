-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_continuous_mulM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:12.473064+00:00
-- url     : https://prove2.me/submissions/47c83897-c7b5-496a-8e25-72bc26b4dd78

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA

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
theorem _root_.solution : Continuous (mulM (k := k) (r := r)) := by
  unfold mulM
  exact continuous_fst.matrix_mul continuous_snd
end ReciprocityTheory.ChartRestriction.DS.Mult1
