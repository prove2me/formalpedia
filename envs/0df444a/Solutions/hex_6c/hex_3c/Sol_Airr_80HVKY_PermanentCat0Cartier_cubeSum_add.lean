-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.cubeSum_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:52:10.242331+00:00
-- url     : https://prove2.me/submissions/2bf31eac-555d-47a9-95bc-ba27c7c2a7c8

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution : ∀ (dim : Nat) (f g : (Fin dim → Bool) → Int),
    cubeSum dim (fun x => f x + g x) = cubeSum dim f + cubeSum dim g := by
  intro dim
  induction dim with
  | zero => intro f g; simp [cubeSum]
  | succ d ih =>
    intro f g
    simp only [cubeSum]
    rw [ih, ih]
    omega
