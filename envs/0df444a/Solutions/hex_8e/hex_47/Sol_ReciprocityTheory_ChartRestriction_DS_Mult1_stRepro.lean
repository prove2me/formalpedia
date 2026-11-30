-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stRepro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:32.873663+00:00
-- url     : https://prove2.me/submissions/694491bd-fcf3-4806-98e4-1af260729458

import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_91.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepro
import Theorems.hex_28.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_reproducing_snd
import Theorems.hex_51.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_repro_setup
import Theorems.hex_2c.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_reproducing_fst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReproducingFormula
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StRepro := by
  intro k r Wp _ _ _ D X hD _ haM d hd u hu v hv
  obtain ⟨hCG, hCW, hCN, hL, ha, hIG, hIS⟩ := repro_setup h D X hD haM
  exact ⟨reproducing_fst D X hCG hCW hCN hL ha hIG hIS hd hu hv, reproducing_snd D X hCG hCW hCN hL ha hIG hIS hd hu hv⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1
