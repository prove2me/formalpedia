-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership.Hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:44:48.504327+00:00
-- url     : https://prove2.me/submissions/8d201940-9c61-4195-8497-622955e09f86

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulRight
import Theorems.hex_2e.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_GroupMatrixMembership_Hpk_mulVec_mulVec
import Theorems.hex_4d.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_GroupMatrixMembership_mat_eq_of_mulVec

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership
theorem _root_.solution : Hpk k r * Hpk k r = 1 :=
  mat_eq_of_mulVec k r fun v => by rw [← Matrix.mulVec_mulVec, Hpk_mulVec_mulVec, Matrix.one_mulVec]
end ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership
