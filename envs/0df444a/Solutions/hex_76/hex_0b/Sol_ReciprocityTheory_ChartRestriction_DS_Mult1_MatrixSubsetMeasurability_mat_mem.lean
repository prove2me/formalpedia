-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.mat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:30:30.843843+00:00
-- url     : https://prove2.me/submissions/59f2460d-9cf7-45d8-b83c-a53bb2236ddf

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA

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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
variable {k r : ℕ} {U : Set (Mat k r)}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
theorem _root_.solution {hU : IsClosedSubgroup U} (g : SG hU) : mat g ∈ U := by
  exact g.2
end ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
