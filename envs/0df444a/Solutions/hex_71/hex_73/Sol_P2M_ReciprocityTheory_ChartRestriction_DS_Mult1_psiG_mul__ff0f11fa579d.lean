-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiG_mul__ff0f11fa579d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:43.226138+00:00
-- url     : https://prove2.me/submissions/87dcfd79-1f0d-499b-92be-193221cde1ff

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_22.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_of_psiG
import Theorems.hex_49.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (u x : Formalism.REAL.UJ (epsG k r)) : psiG k r (u * x) = lmulM (psiM k r u) (psiG k r x) := by
  rw [lmulM, of_psiG, psiG, psiM_mul]
  try rfl
end ReciprocityTheory.ChartRestriction.DS.Mult1
