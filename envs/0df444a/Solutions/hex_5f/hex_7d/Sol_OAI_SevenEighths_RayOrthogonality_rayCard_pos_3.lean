-- Prove2me | solution 3 for OAI.SevenEighths.RayOrthogonality.rayCard_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:36:31.999237+00:00
-- url     : https://prove2.me/submissions/85945f99-0e0b-4274-a94f-cf563cc88f80

import Definitions.hex_9b.hex_09.Def_OAI_NumberTheory_DirichletL_IdealCharacter
import Mathlib.NumberTheory.MulChar.Duality
import Definitions.hex_96.hex_eb.Def_OAI_NumberTheory_DirichletL_RayOrthogonality
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.RayOrthogonality
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite (A ⧸ M)]
theorem solution : 0 < rayCard M := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold rayCard; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
