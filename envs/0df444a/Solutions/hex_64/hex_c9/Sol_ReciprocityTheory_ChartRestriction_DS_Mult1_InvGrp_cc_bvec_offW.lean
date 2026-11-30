-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.cc_bvec_offW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:08:23.923931+00:00
-- url     : https://prove2.me/submissions/a8e44ca4-7b4a-43cc-85eb-645adc9af545

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Theorems.hex_18.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_conj_bvec
import Theorems.hex_36.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_offW
import Theorems.hex_57.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_bvec_offW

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
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
variable (hG : IsClosedSubgroup (GV k r)) (hEG : embWb k r γ ∈ GV k r)
include hG hEG
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
theorem _root_.solution (j : Fin (2 * r + k + 1)) (hj : ¬ isW k r j) : cc γ (bvec j) = bvec j := by
  rw [cc_offW (hG.unit _ hEG) _ (bvec_offW j hj)]
  exact conj_bvec j
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
