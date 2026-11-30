-- Prove2me | solution 1 for GlobalTheory.T.interlaced_signed_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:54:08.196681+00:00
-- url     : https://prove2.me/submissions/7d1197c6-e70c-4c69-9eb8-fbdd42a2ebdc

import Mathlib
import Definitions.hex_e5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParameters
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_ba.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParametersStatement
import Theorems.hex_40.hex_25.Thm_GlobalTheory_SignedHC_GridData_interlaced_pi_zero_and_D0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ} {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool}, 0 < G.ga → 1 ≤ G.v G.k + G.b 1 → IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' → GlobalTheory.SepReal.Interlaced ε lam ε' mu := by
  first | exact @GlobalTheory.SignedHC.GridData.interlaced_pi_zero_and_D0 | exact GlobalTheory.SignedHC.GridData.interlaced_pi_zero_and_D0 | (intros; apply GlobalTheory.SignedHC.GridData.interlaced_pi_zero_and_D0 <;> assumption)
end _root_.GlobalTheory.T
