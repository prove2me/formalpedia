-- Prove2me | solution 3 for FunctorialResolution.Blowup.idealSheafData_prod_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:30.399515+00:00
-- url     : https://prove2.me/submissions/55a6b05e-2638-49ea-829f-2bb7134b50f8

import Mathlib
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open FunctorialResolution FunctorialResolution.Blowup
theorem solution (X : Scheme.{u}) (D : X.IdealSheafData)
    (E : List X.IdealSheafData) : (D :: E).prod = D * E.prod := by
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
  | (try unfold prod; try unfold E.prod; first | rfl | ring | abel | norm_num | simp_all | grind)
