-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ccrMemAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:27:53.055408+00:00
-- url     : https://prove2.me/submissions/a1bd85db-8291-4caa-ab34-8a94ed93b973

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_62.hex_2e.Thm_Formalism_IndefR_Fock_Alg_opPow_mem
import Theorems.hex_87.hex_48.Thm_Formalism_IndefR_Fock_Alg_pt_sum
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution : CCRMemAbs := by
  classical
  unfold CCRMemAbs
  intro ι X _ Sm aP aM v h hv P
  rw [pt_sum]
  have key : ∀ s : Finset (ι →₀ ℕ), ∑ α ∈ s, P.coeff α • opPow aP α v ∈ Sm := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h.zero_mem
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact h.add_mem _ _ (h.smul_mem _ _ (opPow_mem h hv a)) ih
  exact key _
end Formalism.IndefR.Fock.Alg
