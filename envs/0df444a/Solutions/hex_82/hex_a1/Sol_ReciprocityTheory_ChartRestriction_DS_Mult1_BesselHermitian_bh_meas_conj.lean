-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian.bh_meas_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:27.081774+00:00
-- url     : https://prove2.me/submissions/72ca04b2-610f-4128-bffc-e4a290d8079f

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ab.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeHerm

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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
theorem _root_.solution (a : Mat k r) : Measurable (conjM (k := k) (r := r) a) := by
  apply Continuous.measurable
  show Continuous fun x : Mat k r => a * x * a⁻¹
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
