-- Prove2me | solution 1 for GlobalTheory.IrreducibleUnitaryDensity.comm_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:38.245721+00:00
-- url     : https://prove2.me/submissions/fe6791b2-dfac-48e5-b607-b53feb4d0325

import Mathlib
import Definitions.hex_d6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleUnitaryVectorDensity
import Theorems.hex_af.hex_a5.Thm_GlobalTheory_IrreducibleUnitaryDensity_diag_apply
import Theorems.hex_8f.hex_a9.Thm_GlobalTheory_IrreducibleUnitaryDensity_diag_incl
import Theorems.hex_9f.hex_03.Thm_GlobalTheory_IrreducibleUnitaryDensity_sum_incl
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
theorem _root_.solution (P : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
    (c : Fin n → Fin n → ℂ) (hc : ∀ i j x, P (incl j x) i = c i j • x) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin n => H)) : P (diag n T x) = diag n T (P x) := by
  rw [← sum_incl x]
  simp only [map_sum, diag_incl]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext i
  simp [hc]
end GlobalTheory.IrreducibleUnitaryDensity
