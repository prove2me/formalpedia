-- Prove2me | solution 1 for Auto.aux_fourierPlane_lMultiplierAtScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:50.930958+00:00
-- url     : https://prove2.me/submissions/7c7ebbb7-949f-46ec-9243-ea24015487c2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_fa.hex_5c.Thm_Auto_aux_fourierPlane_diagonalConvolution

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    {t : ℝ} (ht : 0 < t) (i : Fin γ.k) (j : ℤ) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplierAtScale γ t i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        aux_fourierReal (standardBumpRescale t) (ξ.1 + ξ.2) := by
  change aux_fourierPlane (fun v : RealPlane => ∫ p : ℝ,
    hMultiplier γ i j (v.1 - p, v.2 - p) * standardBumpRescale t p) ξ = _
  exact aux_fourierPlane_diagonalConvolution
    (hMultiplier γ i j) (standardBumpRescale t)
    (hMultiplier_memDoubleSequence γ i j)
    (aux_standardBumpRescale_memW0 ht) ξ
end Auto
