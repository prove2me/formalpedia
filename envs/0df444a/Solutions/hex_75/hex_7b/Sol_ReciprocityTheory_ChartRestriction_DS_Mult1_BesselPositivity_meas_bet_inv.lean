-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.meas_bet_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:24:31.771922+00:00
-- url     : https://prove2.me/submissions/b8828904-e820-41aa-9535-c4ad437bf4a7

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_bc.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_bet
import Theorems.hex_9e.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_cont_mul
import Theorems.hex_81.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_meas_inv
import Theorems.hex_d6.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_sP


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution : Measurable (fun w : Mt k r × (Mt k r × Mt k r) => bet D (Matrix.of w.1 * (sP w.2)⁻¹)) :=
  (meas_bet D).comp (bp_cont_mul.measurable.comp (measurable_fst.prodMk (bp_meas_inv.comp (meas_sP.comp measurable_snd))))
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
