-- Prove2me | solution 2 for N4Code.Even_add_of_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:46.51649+00:00
-- url     : https://prove2.me/submissions/58045a75-6862-4b74-9ab7-6888f68b8a11

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution {a b : ℕ} (h : Even a ↔ Even b) : Even (a + b) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Even; first | tauto | simp_all | grind | aesop)
