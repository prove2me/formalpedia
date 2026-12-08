-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsOriginalCuspForgetLevel_projection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:56:24.18873+00:00
-- url     : https://prove2.me/submissions/c8de79be-49d5-49c1-ae59-d1b145973666

import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
import Definitions.hex_80.hex_2c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLevelCuspArithmetic
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular Pointwise
noncomputable section
theorem solution (N M : ℕ) [NeZero N] [NeZero M]
    (hNM : N ∣ M) (ρ : SL(2, ℤ)) :
    lpsOriginalCuspForgetLevel N M hNM (lpsOriginalCuspOrbit M ρ) = lpsOriginalCuspOrbit N ρ := by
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
  | (try unfold lpsOriginalCuspForgetLevel; try unfold lpsOriginalCuspOrbit; first | rfl | omega | ring | norm_num | simp_all | grind)
