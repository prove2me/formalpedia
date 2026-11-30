-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.measurable_orbL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:15:11.679371+00:00
-- url     : https://prove2.me/submissions/241bd07d-c6ff-4585-8306-1ec719d2e1ed

import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Theorems.hex_4e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_sigmaFinite_of_haarOn
import Theorems.hex_5f.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_Gm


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
open scoped ENNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
theorem _root_.solution (D : RealPlaceData k r Wp Wp) {f : Mt k r → ℝ≥0∞} (hf : Measurable f) : Measurable (orbL D f) := by
  have sW := sigmaFinite_of_haarOn D.haarW
  have sN := sigmaFinite_of_haarOn D.haarN
  exact (hf.comp measurable_Gm).lintegral_prod_left'
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
