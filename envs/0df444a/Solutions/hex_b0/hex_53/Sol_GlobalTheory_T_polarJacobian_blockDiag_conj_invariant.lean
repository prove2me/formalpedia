-- Prove2me | solution 1 for GlobalTheory.T.polarJacobian_blockDiag_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:03:44.269405+00:00
-- url     : https://prove2.me/submissions/95d26786-558b-4b1c-83e9-8e8b1106f458

import Mathlib
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_02.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariantStatement
import Theorems.hex_88.hex_89.Thm_GlobalTheory_PolarU_Conj_polJ_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (k k' Y : Mat p q), k * k' = 1 → IsKC k → IsKC k' → polJ (k * Y * k') = polJ Y := by
  first | exact @GlobalTheory.PolarU.Conj.polJ_conj | exact GlobalTheory.PolarU.Conj.polJ_conj | (intros; apply GlobalTheory.PolarU.Conj.polJ_conj <;> assumption)
end _root_.GlobalTheory.T
