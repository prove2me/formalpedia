-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.FreeOrbitCoordinates.freeOrbitEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.893373+00:00
-- url     : https://prove2.me/submissions/20a35831-d860-41b2-8ed9-5d7fe365562e

import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_02.hex_47.Def_QEC_Coding_BalancedProduct_FreeOrbitCoordinates
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.FreeOrbitCoordinates
universe u v
variable (G : Type u) (X : Type v) [Group G] [MulAction G X]
theorem solution [IsCancelSMul G X]
    (o : OrbitIndex G X) (g : G) :
    (freeOrbitEquiv G X).symm (o, g) = g • orbitRep G X o := by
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
  | (try unfold freeOrbitEquiv; try unfold symm; try unfold orbitRep; first | rfl | simp_all | ring | omega | grind | aesop)
