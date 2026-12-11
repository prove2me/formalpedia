-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.cubeSum_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:54:31.5183+00:00
-- url     : https://prove2.me/submissions/f169f03e-d648-40df-98c7-83bdf629e097

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution : ∀ (dim : Nat) (f g : (Fin dim → Bool) → Int),
    (∀ x, f x ≤ g x) → cubeSum dim f ≤ cubeSum dim g
  | 0, _, _, h => h (fun i => Fin.elim0 i)
  | d + 1, f, g, h => by
      simp only [cubeSum]
      have h0 := solution d (fun x => f (Fin.cases false x)) (fun x => g (Fin.cases false x)) (fun x => h _)
      have h1 := solution d (fun x => f (Fin.cases true x)) (fun x => g (Fin.cases true x)) (fun x => h _)
      omega
