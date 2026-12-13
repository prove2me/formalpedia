-- Prove2me | solution 2 for GroundTheory.Automorphic.coe_diagonalGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:18.625031+00:00
-- url     : https://prove2.me/submissions/85d76cad-8a7c-4a4c-9d45-029792fd3993

import Mathlib
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (n) (R : Type*) [CommRing R]
variable {n R}
theorem solution (d : n → Rˣ) :
    (diagonalGL d : Matrix n n R) = diagonal fun k => (d k : R) := by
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
