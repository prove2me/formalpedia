-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.gbar_mem_GV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:06.256665+00:00
-- url     : https://prove2.me/submissions/71dc0d88-81f8-4b70-b71d-e90c02b54c7d

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Theorems.hex_ed.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_conj_mem_GV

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
theorem _root_.solution (g : Mat k r) (hg : g ∈ GV k r) : gbar k r γ g ∈ GV k r := by
  unfold gbar
  have hEi := hG.inv_mem _ hEG
  exact hG.mul_mem _ (hG.mul_mem _ hEG _ (conj_mem_GV _ (hG.mul_mem _ (hG.mul_mem _ hEi _ hg) _ hEG))) _ hEi
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
