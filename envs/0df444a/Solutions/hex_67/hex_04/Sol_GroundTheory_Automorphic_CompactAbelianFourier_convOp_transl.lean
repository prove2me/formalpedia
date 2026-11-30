-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.convOp_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:24:06.349149+00:00
-- url     : https://prove2.me/submissions/f1b1e023-f4c9-4e63-a47a-cdf48064d656

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_aa.hex_3f.Thm_GroundTheory_Automorphic_CompactAbelianFourier_coeFn_transl
import Theorems.hex_ff.hex_31.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convOp_ae
import Theorems.hex_f6.hex_24.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (h : C) (f : Lp ℂ 2 μ) :
    convOp μ ψ (transl μ h f) = transl μ h (convOp μ ψ f) := by
  refine Lp.ext ?_
  have e2 : (transl μ h (convOp μ ψ f) : C → ℂ) =ᵐ[μ] fun x => convFun μ ψ f (h * x) := by
    filter_upwards [coeFn_transl μ h (convOp μ ψ f),
      (measurePreserving_mul_left μ h).quasiMeasurePreserving.ae_eq_comp (convOp_ae μ ψ f)]
      with x h1 h2
    rw [h1]
    exact h2
  refine (convOp_ae μ ψ _).trans (e2.trans (Eventually.of_forall fun x => ?_)).symm
  exact (convFun_transl μ ψ h f x).symm
end GroundTheory.Automorphic.CompactAbelianFourier
