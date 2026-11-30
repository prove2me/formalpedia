-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.isSelfAdjoint_convOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:33:34.900256+00:00
-- url     : https://prove2.me/submissions/bc64366f-26d8-4884-9d70-c7c63e96c7ca

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_cc.hex_7c.Thm_GroundTheory_Automorphic_CompactAbelianFourier_integrable_of_L2
import Theorems.hex_6b.hex_37.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_convOp_left
import Theorems.hex_0e.hex_6f.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_convOp_right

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
theorem _root_.solution (hψ : ∀ z, ψ z⁻¹ = ψ z) : IsSelfAdjoint (convOp μ ψ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪convOp μ ψ f, g⟫_ℂ = ⟪f, convOp μ ψ g⟫_ℂ
  rw [inner_convOp_left, inner_convOp_right]
  have hint : Integrable (Function.uncurry fun x y => (ψ (x / y) : ℂ) * (conj (f y) * g x))
      (μ.prod μ) := by
    have hp : Integrable (fun z : C × C => g z.1 * conj (f z.2)) (μ.prod μ) :=
      (integrable_of_L2 μ g).mul_prod ((integrable_of_L2 μ f).norm.mono'
        (Complex.continuous_conj.comp_aestronglyMeasurable (integrable_of_L2 μ f).1)
        (Eventually.of_forall fun y => by simp))
    refine (hp.bdd_mul (continuous_kerFun ψ).aestronglyMeasurable
      (Eventually.of_forall (norm_kerFun_le ψ))).congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, kerFun]
    ring
  rw [integral_integral_swap hint]
  congr 1
  funext y
  congr 1
  funext x
  rw [← hψ (x / y), inv_div]
end GroundTheory.Automorphic.CompactAbelianFourier
