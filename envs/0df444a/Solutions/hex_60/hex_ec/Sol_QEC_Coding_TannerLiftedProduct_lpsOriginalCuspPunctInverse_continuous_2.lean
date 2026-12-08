-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalCuspPunctInverse_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:08.025996+00:00
-- url     : https://prove2.me/submissions/8a84d5d4-f6d3-46c0-9ff3-0afa019858af

import Definitions.hex_a2.hex_ce.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactCore
import Definitions.hex_f6.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledCusps
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Pointwise Modular
noncomputable section
open scoped Classical
theorem solution (N : ℕ) [NeZero N] (ρ : SL(2,ℤ)) :
    Continuous (lpsOriginalCuspPunctInverse N ρ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lpsOriginalCuspPunctInverse; first | fun_prop | continuity | measurability | simp_all | aesop)
