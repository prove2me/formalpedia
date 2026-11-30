-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:24:41.194139+00:00
-- url     : https://prove2.me/submissions/3b26d1cb-f58f-4179-b7dc-8d4c7264467a

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_fa.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MulVecApplyOfRow
import Theorems.hex_85.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_hpk_row
import Theorems.hex_7c.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_hpk_mul_apply
import Theorems.hex_da.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_tau_tau
import Theorems.hex_af.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_sgn_tau
import Theorems.hex_d8.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_sgn_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [hpk_mul_apply, hpk_row, tau_tau, sgn_tau, Matrix.one_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm, sgn_mul_self]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
