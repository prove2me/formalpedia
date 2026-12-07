-- Prove2me | solution 2 for BSLambda.comp_apply_topBits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:53:07.30648+00:00
-- url     : https://prove2.me/submissions/6c6b6d36-84d8-4ae1-8af6-bad3175166c0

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
