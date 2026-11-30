-- Prove2me | solution 1 for Auto.aux_diagonalDerivative_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:27.98268+00:00
-- url     : https://prove2.me/submissions/27f7946f-a40f-4a3f-b203-065033342e51

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    {f g : RealPlane → ℝ} {v : RealPlane}
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (v.1 + t, v.2 + t)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ => g (v.1 + t, v.2 + t)) 0) :
    aux_diagonalDerivative (fun w : RealPlane => f w - g w) v =
      aux_diagonalDerivative f v - aux_diagonalDerivative g v := by
  unfold aux_diagonalDerivative
  exact deriv_sub hf hg
end Auto
