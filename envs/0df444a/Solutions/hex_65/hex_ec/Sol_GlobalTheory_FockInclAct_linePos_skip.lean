-- Prove2me | solution 1 for GlobalTheory.FockInclAct.linePos_skip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:02.98041+00:00
-- url     : https://prove2.me/submissions/e4973c7e-da4a-4928-916e-3ac7f3ef3f3b

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))
namespace GlobalTheory.FockInclAct
theorem _root_.solution (a : Ix P Q) (c : Ix R S) :
    linePos ((a, skipIx r₀ s₀ c) : Ln P Q (R + 1) (S + 1)) = linePos ((a, c) : Ln P Q R S) := by
  rcases a with a | a <;> rcases c with c | c <;> rfl
end GlobalTheory.FockInclAct
