-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.weight_iff_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:50:02.957265+00:00
-- url     : https://prove2.me/submissions/6f1ae210-634a-4956-ab3b-7d0323991e8f

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Theorems.hex_4d.hex_bf.Thm_Formalism_CohomologicalDescent_LC_lc_c_casVal_path
import Theorems.hex_b4.hex_f6.Thm_Formalism_CohomologicalDescent_LC_casimir_from_x
import Theorems.hex_9e.hex_9f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_eigen_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LC
theorem _root_.solution : WtIff := by
  intro K P M q _ _ _ _ _ EM n lam2 κ ρ h0 hs z
  constructor
  · intro hz
    refine ⟨?_, fun j => ?_⟩
    · have := hz 0 (Nat.zero_le _)
      rwa [h0] at this
    · exact (path_eigen_holds K P M q EM n κ ρ hs z hz).1 j
  · intro hz j hj
    rw [casimir_from_x K P M q EM n lam2 _ z hz j hj, lc_c_casVal_path lam2 κ ρ h0 hs j hj]
end Formalism.CohomologicalDescent.LC
