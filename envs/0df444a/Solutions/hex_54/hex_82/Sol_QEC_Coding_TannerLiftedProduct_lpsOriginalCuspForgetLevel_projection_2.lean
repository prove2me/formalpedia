-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalCuspForgetLevel_projection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:42:00.625187+00:00
-- url     : https://prove2.me/submissions/f28f4c1c-3d73-4e6d-a945-cc14a9305c94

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
