-- Prove2me | solution 1 for GlobalTheory.IrreducibleUnitaryDensity.diag_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:17:49.315719+00:00
-- url     : https://prove2.me/submissions/07eb737c-4ff5-473c-bcd5-44a996781c82

import Mathlib
import Definitions.hex_d6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleUnitaryVectorDensity
import Theorems.hex_af.hex_a5.Thm_GlobalTheory_IrreducibleUnitaryDensity_diag_apply
import Theorems.hex_7f.hex_e4.Thm_GlobalTheory_IrreducibleUnitaryDensity_incl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IrreducibleUnitaryDensity.diag_apply

set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.IrreducibleUnitaryDensity
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
namespace GlobalTheory.IrreducibleUnitaryDensity
theorem _root_.solution (T : H →L[ℂ] H) (j : Fin n) (x : H) :
    diag n T (incl j x) = incl j (T x) := by
  ext i
  simp only [diag_apply, incl_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
end GlobalTheory.IrreducibleUnitaryDensity
