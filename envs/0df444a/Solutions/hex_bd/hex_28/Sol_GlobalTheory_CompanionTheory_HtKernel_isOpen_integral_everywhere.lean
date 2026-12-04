-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.isOpen_integral_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:57.324735+00:00
-- url     : https://prove2.me/submissions/967ec2bb-7968-4b09-a343-15d8d83f0656

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
open AutomorphicForm
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution :
    IsOpen {u : AdelicGLn.AdelicGL K n | ∀ v : HeightOneSpectrum (𝓞 K), finAt v u ∈ GLnLocal.integralGL (v.adicCompletion K) n} := by
  have ho := RestrictedProduct.isOpen_forall_mem
    (R := fun v : HeightOneSpectrum (𝓞 K) => GL (Fin n) (v.adicCompletion K))
    (A := fun v => (GLnLocal.integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K))))
    fun v => GLnLocal.isOpen_integralGL _ n
  exact ho.preimage (continuous_snd.comp (AdelicGLn.restrictedProductEquiv K n).continuous)
end GlobalTheory.CompanionTheory.HtKernel
