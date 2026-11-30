-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.gbar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:18:00.195065+00:00
-- url     : https://prove2.me/submissions/6db37167-e1a8-4b7a-829f-c477271562b3

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Theorems.hex_12.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mul
import Theorems.hex_ab.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_one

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
variable (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
variable {γ}
variable (hE : IsUnit (embWb k r γ).det)
include hE
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
theorem _root_.solution (A : Mat k r) (hA : IsUnit A.det) : gbar k r γ A⁻¹ = (gbar k r γ A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← gbar_mul hE, Matrix.mul_nonsing_inv _ hA, gbar_one hE]
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
