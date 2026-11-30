-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_X_yVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:08:50.572795+00:00
-- url     : https://prove2.me/submissions/e975061a-5dd6-48cb-9098-54a0c5bf5927

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t t' : T) (X : Matrix κ κ R) (b : Fin q) (j : κ) :
    colDerM (p := p) t X (MvPolynomial.X (yVar t' b j)) =
      if t' = t then -yForm t b (fun r => X r j) else 0 := by
  simp [colDerM, mkDerivation_X]
end GlobalTheory.Harm
