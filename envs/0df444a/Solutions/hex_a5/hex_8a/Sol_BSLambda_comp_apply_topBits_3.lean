-- Prove2me | solution 3 for BSLambda.comp_apply_topBits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:24.662412+00:00
-- url     : https://prove2.me/submissions/04c982d8-e4cb-4c16-82e1-3d6ec67ac3a9

module
public import Definitions.hex_1a.hex_eb.Def_LeanPool_BlockSpectralSensitivity_Spectral_OpNorm
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
public import Definitions.hex_f1.hex_08.Def_LeanPool_BlockSpectralSensitivity_Spectral_Multiplicative
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open scoped Matrix
variable {W V : Type*}
theorem solution (f : Input W → Bool) (g : Input V → Bool) (x : Input (W × V)) :
    comp f g x = f (topBits g x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold comp; try unfold topBits; first | rfl | ring | abel | norm_num | simp_all | grind)
