-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.to_symmetric_y_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:33.541415+00:00
-- url     : https://prove2.me/submissions/0f0ff0c0-7cdb-4e78-97b5-f3e09a91904b

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Theorems.hex_08.hex_48.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_apply
import Theorems.hex_95.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply
import Theorems.hex_6a.hex_93.Thm_Formalism_CohomologicalDescent_Symmetrization_permTensor_apply_comp
import Theorems.hex_88.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_perm_eq
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LC
theorem _root_.solution : ToSymYX := by
  intro K R P M _ _ _ _ _ _ _ n σ z
  rw [← toSym_perm_eq (k := K) (permX K σ⁻¹ z) σ]
  congr 1
  funext g
  simp [permTensor_apply_comp, permFirst_apply, permSecond_apply]
end Formalism.CohomologicalDescent.LC
