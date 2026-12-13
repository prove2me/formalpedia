-- Prove2me | solution 2 for GroundTheory.ProfCoh.kummerPairingRight_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:35.234246+00:00
-- url     : https://prove2.me/submissions/26717178-1cb6-400e-aed7-43a4e1221538

import Mathlib
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open Polynomial
variable (K : Type*) [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
variable (L : Type*) [Field L] [Algebra K L]
variable {K n L}
variable (K n L)
theorem solution (x : kummerGroup K n L) (σ : Gal(L/K)) :
    kummerPairingRight K n L x σ = kummerPairing K n L σ x := by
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
  | (try unfold kummerPairingRight; try unfold kummerPairing; first | rfl | simp_all | ring | omega | grind | aesop)
