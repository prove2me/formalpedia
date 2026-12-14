-- Prove2me | solution 2 for Reformulated.TransposeInverseTheory.coe_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:10.224803+00:00
-- url     : https://prove2.me/submissions/1f4c4428-10f5-425c-9ee9-dfbad1c97e09

import Mathlib
import Definitions.hex_e8.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_TransposeInverse_TransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Reformulated Reformulated.TransposeInverseTheory
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
theorem solution (g : GL n R) :
    ((transposeInv g : GL n R) : Matrix n n R) = ((g⁻¹ : GL n R) : Matrix n n R)ᵀ := by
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
