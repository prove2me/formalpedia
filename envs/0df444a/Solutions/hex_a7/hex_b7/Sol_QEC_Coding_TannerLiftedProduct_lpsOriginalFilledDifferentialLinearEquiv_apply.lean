-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalFilledDifferentialLinearEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T04:04:41.616697+00:00
-- url     : https://prove2.me/submissions/9162b5ca-6535-4907-a8e7-4360761af744

import Definitions.hex_6a.hex_94.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledDifferential
import Definitions.hex_74.hex_69.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledConnected
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Definitions.hex_26.hex_0b.Def_QEC_Coding_ExpanderCodes_LPSOriginalHolomorphicDifferentialComparison

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Pointwise Modular Bundle
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hN : 4 ∣ N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    lpsOriginalFilledDifferentialLinearEquiv N hN f =
      lpsOriginalFilledHolomorphicDifferential N hN f := rfl
end QEC.Coding.TannerLiftedProduct
