-- Prove2me | solution 3 for BSLambda.comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:01.2633+00:00
-- url     : https://prove2.me/submissions/98e1042a-6d7d-4a99-85b4-33cfa206eae7

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open Function
universe u
theorem solution {W V : Type*} (f : Input W → Bool) (g : Input V → Bool)
    (x : Input (W × V)) : comp f g x = f fun w ↦ g fun v ↦ x (w, v) := by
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
  | (try unfold comp; first | rfl | simp_all | ring | omega | grind | aesop)
