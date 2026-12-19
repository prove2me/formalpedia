-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.GM.uiwMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:54:22.954131+00:00
-- url     : https://prove2.me/submissions/3c6abddc-d22d-4400-8449-4622e48194ee

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
import Definitions.hex_55.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwMul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_28.hex_fd.Thm_UpperTheory_ConvolutionTheory_Tf_uiwPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
namespace UpperTheory.ConvolutionTheory.GM
theorem _root_.solution :
    UiwMul := by
  intro K _ _ n _ μ _ w ν ν' hν hν'
  exact (UpperTheory.ConvolutionTheory.Tf.uiwPow K n μ w ν ν' hν hν').1.symm
end UpperTheory.ConvolutionTheory.GM
