-- Prove2me | solution 3 for WeilConjectures.Etale.affineLineNaturalMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:28.657881+00:00
-- url     : https://prove2.me/submissions/23d3c144-48e7-40cf-9694-3d51e7f84405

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
  | (try unfold affineLineNaturalMap; try unfold map; try unfold etaleAug; first | rfl | ring | abel | norm_num | simp_all | grind)
