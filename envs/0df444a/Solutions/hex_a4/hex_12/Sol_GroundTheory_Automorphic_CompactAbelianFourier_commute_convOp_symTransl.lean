-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.commute_convOp_symTransl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:40:18.342374+00:00
-- url     : https://prove2.me/submissions/585e366c-0654-4051-8f1f-db6d9a7026ee

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_67.hex_04.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convOp_transl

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
theorem _root_.solution (i : Bool × C) : Commute (convOp μ ψ) (symTransl μ i) := by
  have c : ∀ h, Commute (convOp μ ψ) (transl μ h) := fun h =>
    ContinuousLinearMap.ext fun f => by
      change convOp μ ψ (transl μ h f) = transl μ h (convOp μ ψ f)
      exact convOp_transl μ ψ h f
  obtain ⟨b, h⟩ := i
  cases b <;> simp only [symTransl]
  · exact ((c _).sub_right (c _)).smul_right _
  · exact (c _).add_right (c _)
end GroundTheory.Automorphic.CompactAbelianFourier
