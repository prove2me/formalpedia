-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.tensor_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:08:59.38068+00:00
-- url     : https://prove2.me/submissions/ce17e2b5-8ba1-418d-b32d-872aa337cfb8

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_42.hex_d2.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_succ
import Theorems.hex_b6.hex_0d.Thm_Formalism_CohomologicalDescent_LP_lpc_eps_mul
import Theorems.hex_0a.hex_72.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_comm_eps
import Theorems.hex_f1.hex_5b.Thm_Formalism_CohomologicalDescent_LP_lpc_eps_one
import Theorems.hex_97.hex_c0.Thm_Formalism_CohomologicalDescent_LP_lpc_formMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution : TensTower := by
  intro K P M q _ _ _ _ _ _ _ EM B n h
  exact
    { form := fun j _ => lpc_formMod EM B n h j
      step := fun j _ a b => lpc_Dpart_succ K EM j a b
      unit_mul := fun j _ a b c d => lpc_eps_mul K j a b c d
      unit_one := fun j hj => lpc_eps_one K j hj
      comm := fun i j hij _ a b c d => lpc_Dpart_comm_eps K EM i j hij a b c d }
end Formalism.CohomologicalDescent.LP
