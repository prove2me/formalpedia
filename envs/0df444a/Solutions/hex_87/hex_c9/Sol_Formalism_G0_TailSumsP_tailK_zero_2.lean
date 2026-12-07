-- Prove2me | solution 2 for Formalism.G0.TailSumsP.tailK_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:10.726618+00:00
-- url     : https://prove2.me/submissions/ab97453b-8b23-40ce-a6f9-cb4ef7cf28f3

import Definitions.hex_ae.hex_57.Def_Formalism_SubspaceCounting_StatementC
import Definitions.hex_00.hex_e4.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TailSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.G0
open Formalism.G0.TailSumsP
theorem solution {K : ℕ} (α : Fin K → ℕ) : tailK α 0 = ∑ l, α l := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
