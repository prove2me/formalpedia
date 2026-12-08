-- Prove2me | solution 3 for GlobalTheory.ddCharDiag_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:39.806146+00:00
-- url     : https://prove2.me/submissions/46c664fb-65f7-4cc3-8d29-8f3a0bd28c52

import Mathlib
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
  {A : Type} [CommGroup A]
theorem solution (d : n → Rˣ) :
    ((ddCharDiag d : GL n R) : Matrix n n R) = diagonal fun i => (d i : R) := by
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
