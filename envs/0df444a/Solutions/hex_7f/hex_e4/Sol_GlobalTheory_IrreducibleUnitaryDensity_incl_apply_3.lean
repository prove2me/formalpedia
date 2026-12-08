-- Prove2me | solution 3 for GlobalTheory.IrreducibleUnitaryDensity.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:24.577486+00:00
-- url     : https://prove2.me/submissions/f3c9cf23-f843-4944-b5a5-474366912dbc

import Mathlib
import Definitions.hex_d6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleUnitaryVectorDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.IrreducibleUnitaryDensity
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
theorem solution (j : Fin n) (x : H) (i : Fin n) :
    (incl j x : PiLp 2 (fun _ : Fin n => H)) i = (Pi.single j x : Fin n → H) i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
