-- Prove2me | solution 3 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderVertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:30.210514+00:00
-- url     : https://prove2.me/submissions/a9039a2d-86a2-4589-a98b-76b1922678b2

import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26TannerLocalRegularity
open Module
open BDL26FiniteAlternatingCore
open BDL26FiniteTannerSquare
universe u
theorem solution :
    Fintype.card (QDoubleCylinderVertex baseTannerSquarePresentation
      (0 : BaseQubit) scaleFive) = 6 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold BaseQubit; try unfold scaleFive; first | rfl | omega | ring | norm_num | simp_all | grind)
