-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exDecomp_9354731cc53c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:27.188104+00:00
-- url     : https://prove2.me/submissions/6e81168c-0e26-4447-861a-38e9164e8615

import Mathlib
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
open Shape
open EndData HostPrimes LimitData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
namespace Shape
theorem _root_.solution :
    Shape.ex.IsDecomp
      (∑ k : Fin Shape.ex.N, ∑ τ, Shape.ex.pSum ((k : ℕ) + 1) τ * Shape.exDecompQ k τ)
      Shape.exDecompQ := by
  refine ⟨fun k τ => ?_, rfl⟩
  by_cases hk : (k : ℕ) = 0
  · simp only [Shape.exDecompQ, hk, Nat.sub_zero, if_true]
    simpa using (isHomogeneous_X ℝ (τ, (⟨0, by decide⟩ : Fin Shape.ex.N))).pow Shape.ex.D
  · simp only [Shape.exDecompQ, hk]
    exact isHomogeneous_zero _ _ _
end Shape
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
