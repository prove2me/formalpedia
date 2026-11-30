-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.wbE_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:50.638879+00:00
-- url     : https://prove2.me/submissions/4dba17ad-bce1-4897-b8c7-ad3bca491cc7

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
import Theorems.hex_d5.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_wI_in
import Theorems.hex_9a.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_wI_sub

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
theorem _root_.solution (v : Fin (k + 1) → ℂ) (j : Fin (k + 1)) : wbE k r v (wI k r j) = v j := by
  unfold wbE; rw [dif_pos (wI_in j)]; congr 1; exact wI_sub j
end ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
