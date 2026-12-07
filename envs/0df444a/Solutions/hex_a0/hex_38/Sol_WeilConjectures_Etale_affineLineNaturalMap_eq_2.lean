-- Prove2me | solution 2 for WeilConjectures.Etale.affineLineNaturalMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:55:55.237762+00:00
-- url     : https://prove2.me/submissions/c1061c41-e2c8-4d51-8c3d-0a05b79ae640

import Mathlib
import Definitions.hex_67.hex_db.Def_WeilConjectures_Etale_AffineLineNaturalMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK
theorem solution (A : Type) [CommRing A] (M : Ab.{1}) :
    affineLineNaturalMap A M = (higherDirectImage (P1.π A) 2).map (etaleAug (P1.ιU A) M) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
