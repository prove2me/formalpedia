-- Prove2me | solution 2 for QEC.Distillation.Ngu24Binary.binaryPi3_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.224958+00:00
-- url     : https://prove2.me/submissions/7c2322d1-9745-48f5-a5f6-f734dc7df08f

import Mathlib
import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
import Definitions.hex_34.hex_11.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryTriples
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Ngu24Binary
open Coding
open scoped BigOperators
universe u
variable (J : Type u)
theorem solution (j : J) (q : Fin 512) :
    (binaryPi3 J).symm (j, q) = (j, f256MFEpi3 q) := by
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
  | (try unfold binaryPi3; try unfold symm; try unfold f256MFEpi3; first | rfl | simp_all | ring | omega | grind | aesop)
