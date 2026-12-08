-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalCuspPunctToFull_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:07.737341+00:00
-- url     : https://prove2.me/submissions/0febbb7a-5630-47e9-8c7d-367f29690f1b

import Definitions.hex_a2.hex_ce.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactCore
import Definitions.hex_f6.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledCusps
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Pointwise Modular
noncomputable section
open scoped Classical
theorem solution (N : ℕ) [NeZero N] (ρ : SL(2,ℤ)) :
    Continuous (lpsOriginalCuspPunctToFull N ρ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lpsOriginalCuspPunctToFull; first | fun_prop | continuity | measurability | simp_all | aesop)
