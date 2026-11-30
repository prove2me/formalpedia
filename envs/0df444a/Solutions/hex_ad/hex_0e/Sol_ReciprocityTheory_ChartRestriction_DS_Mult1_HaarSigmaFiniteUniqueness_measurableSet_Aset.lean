-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.measurableSet_Aset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:17:29.862228+00:00
-- url     : https://prove2.me/submissions/3bfc2c52-cfd1-4e6d-9f74-e13891d7eaab

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
import Theorems.hex_a9.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_isClosed_Aset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {U : Set (Mat k r)}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
theorem _root_.solution (hU : IsClosedSubgroup U) : MeasurableSet (Aset U) := by
  exact (isClosed_Aset hU).measurableSet
end ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
