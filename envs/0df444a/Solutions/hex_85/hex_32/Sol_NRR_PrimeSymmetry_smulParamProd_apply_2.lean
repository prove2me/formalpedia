-- Prove2me | solution 2 for NRR.PrimeSymmetry.smulParamProd_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.583722+00:00
-- url     : https://prove2.me/submissions/942b3c5d-a7bf-45f4-b400-170b29f7591d

import Mathlib
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
theorem solution
    [MulAction (PrimeSymmetry hp) X]
    (g : PrimeSymmetry hp) (z : P × X) :
    PrimeSymmetry.smulParamProd (hp := hp) g z = (z.1, g • z.2) := by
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
