-- Prove2me | solution 3 for GroundTheory.Brauer.RightMul.val_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:08.283496+00:00
-- url     : https://prove2.me/submissions/d7ecd8a6-8fe9-4085-beb3-0190a7bcf040

import Mathlib
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct Module
universe u v w
variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {L : Type*} [Field L]
  [Algebra K L]
open GroundTheory.Brauer.RightMul
variable (ι : L →ₐ[K] A)
theorem solution (x y : RightMul ι) : (x + y).val = x.val + y.val := by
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
  | (try unfold val; try unfold x.val; try unfold y.val; first | rfl | simp_all | ring | omega | grind | aesop)
