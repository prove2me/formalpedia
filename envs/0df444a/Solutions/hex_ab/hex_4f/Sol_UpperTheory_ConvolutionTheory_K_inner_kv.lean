-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.K.inner_kv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:28:44.319956+00:00
-- url     : https://prove2.me/submissions/ed223bb8-7965-4a56-bdac-f7f8aa988c7c

import Definitions.hex_ca.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_CuspDecay
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core
open scoped InnerProductSpace
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.K
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace UpperTheory.ConvolutionTheory.K
theorem _root_.solution (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (a : CC K n) (x : G1 K n) (φ : L2 μ) :
    ⟪kv μ a x, φ⟫_ℂ = rconv (Gam K n) μ a φ x := by
  rw [kv, InnerProductSpace.toDual_symm_apply, rconvCLM_apply]
end UpperTheory.ConvolutionTheory.K
