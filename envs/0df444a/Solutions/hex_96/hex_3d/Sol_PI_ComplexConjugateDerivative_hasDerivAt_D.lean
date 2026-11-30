-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.hasDerivAt_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:51:40.184851+00:00
-- url     : https://prove2.me/submissions/ef85ae96-0dca-4289-8580-700a68ded540

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_3c.hex_dc.Thm_PI_ComplexConjugateDerivative_cv_zero
import Theorems.hex_24.hex_da.Thm_PI_ComplexConjugateDerivative_cv_mem
import Theorems.hex_d9.hex_89.Thm_PI_ComplexConjugateDerivative_cv_deriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {b : Bool} {X g : B.Mat k r} {f f' : B.Mat k r → E} {U : Set (B.Mat k r)}
    (hU : IsOpen U) (hgU : g ∈ U) (hgG : g ∈ B.GV k r) (hfe : ∀ h ∈ U, h ∈ B.GV k r → f h = f' h)
    (hd : DifferentiableAt ℝ f' g) (hX : B.inLie k r X) :
    HasDerivAt (fun t : ℝ => f (cv b X g t)) (fderiv ℝ f' g (vel b X g)) 0 := by
  have hc := cv_deriv b X g
  have h0 : cv b X g 0 = g := cv_zero b X g
  have hf' : HasFDerivAt f' (fderiv ℝ f' g) (cv b X g 0) := by
    rw [h0]
    exact hd.hasFDerivAt
  have h1 := hf'.comp_hasDerivAt (0 : ℝ) hc
  refine h1.congr_of_eventuallyEq ?_
  have hU' : cv b X g ⁻¹' U ∈ nhds (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU.mem_nhds hgU)
  filter_upwards [hU'] with t ht
  exact hfe _ ht (cv_mem hgG hX t)
end PI.ComplexConjugateDerivative
