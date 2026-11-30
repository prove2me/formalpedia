-- Prove2me | solution 1 for Auto.aux_fourierReal_standardBumpRescale_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:38.024925+00:00
-- url     : https://prove2.me/submissions/a4471db8-6736-4bce-9b1b-161abe2b84f2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_f4.hex_22.Thm_Auto_aux_fourierReal_standardBumpRescale
public import Theorems.hex_7d.hex_05.Thm_Auto_aux_fourierReal_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (s t u : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    aux_fourierReal (fun x => standardBumpRescale s x - standardBumpRescale t x) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (s * u) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (t * u) := by
  rw [aux_fourierReal_sub _ _
    (aux_standardBumpRescale_memW0 hs) (aux_standardBumpRescale_memW0 ht),
    aux_fourierReal_standardBumpRescale s hs,
    aux_fourierReal_standardBumpRescale t ht]
end Auto
