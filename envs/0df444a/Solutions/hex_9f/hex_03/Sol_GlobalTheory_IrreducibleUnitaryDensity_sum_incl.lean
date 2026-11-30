-- Prove2me | solution 1 for GlobalTheory.IrreducibleUnitaryDensity.sum_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:23:38.570578+00:00
-- url     : https://prove2.me/submissions/9f53c39d-0fe8-4363-ab9c-0833f7e97afb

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
theorem _root_.solution (x : PiLp 2 (fun _ : Fin n => H)) : ∑ j, incl j (x j) = x := by
  ext i
  simp [incl_apply, Finset.sum_apply]
end GlobalTheory.IrreducibleUnitaryDensity
