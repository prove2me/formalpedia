-- Prove2me | solution 1 for GlobalTheory.JointHarm.fockAct2_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:02:21.742839+00:00
-- url     : https://prove2.me/submissions/d715af86-9806-4b0c-81b4-961057c523ed

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution (Z : Mat r s) : fockAct2 p q r s Z = omAct p q r s (kron2 p q Z) := rfl
end GlobalTheory.JointHarm
