-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:14:18.683662+00:00
-- url     : https://prove2.me/submissions/8070799e-9087-4ca6-9822-1d8e949f58d7

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Theorems.hex_a4.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_hpk_row
import Theorems.hex_da.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_hpk_mul_apply
import Theorems.hex_cf.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_tau_tau
import Theorems.hex_87.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_sgn_tau
import Theorems.hex_c7.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_sgn_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [hpk_mul_apply, hpk_row, tau_tau, sgn_tau, Matrix.one_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm, sgn_mul_self]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
