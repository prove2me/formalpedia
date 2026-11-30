-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:26:34.290875+00:00
-- url     : https://prove2.me/submissions/48cf8317-91c9-49d8-9c05-61eafc1e5477

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_Harm_colDerM_X_xVar
import Theorems.hex_4a.hex_34.Thm_GlobalTheory_Harm_colDerM_X_yVar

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
  [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (X Y : Matrix κ κ R) :
    colDerM (p := p) (q := q) t (X + Y) = colDerM t X + colDerM t Y := by
  refine MvPolynomial.derivation_ext fun ⟨t', r, j⟩ => ?_
  rcases r with a | b
  · rw [Derivation.add_apply, colDerM_X_xVar, colDerM_X_xVar, colDerM_X_xVar]
    split_ifs
    · rw [show (X + Y) j = X j + Y j from rfl, map_add]
    · simp
  · rw [Derivation.add_apply, colDerM_X_yVar, colDerM_X_yVar, colDerM_X_yVar]
    split_ifs
    · have : (fun r => (X + Y) r j) = (fun r => X r j) + (fun r => Y r j) := rfl
      rw [this, map_add, neg_add]
    · simp
end GlobalTheory.Harm
