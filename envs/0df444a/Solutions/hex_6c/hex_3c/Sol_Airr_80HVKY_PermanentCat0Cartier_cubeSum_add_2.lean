-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.cubeSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:54:14.601851+00:00
-- url     : https://prove2.me/submissions/00de0288-23d6-49be-91ce-e17cd505ec03

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution : ∀ (dim : Nat) (f g : (Fin dim → Bool) → Int),
    cubeSum dim (fun x => f x + g x) = cubeSum dim f + cubeSum dim g
  | 0, _, _ => rfl
  | d + 1, f, g => by
      simp only [cubeSum]
      rw [solution d (fun x => f (Fin.cases false x)) (fun x => g (Fin.cases false x))]
      rw [solution d (fun x => f (Fin.cases true x)) (fun x => g (Fin.cases true x))]
      omega
