-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalInteriorForgetLevel_projection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:14.179581+00:00
-- url     : https://prove2.me/submissions/abdda0ea-27c6-4420-a53c-de50e449629e

import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
import Definitions.hex_80.hex_2c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLevelCuspArithmetic
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular Pointwise
noncomputable section
theorem solution (N M : ℕ) (hNM : N ∣ M) (τ : ℍ) :
    lpsOriginalInteriorForgetLevel N M hNM ⟦τ⟧ = ⟦τ⟧ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
