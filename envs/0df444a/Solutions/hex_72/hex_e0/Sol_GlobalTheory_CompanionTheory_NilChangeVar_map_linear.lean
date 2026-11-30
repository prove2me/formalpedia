-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilChangeVar.map_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:32.895255+00:00
-- url     : https://prove2.me/submissions/e075547a-f485-4855-9740-9fb6b71890c8

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
namespace GlobalTheory.CompanionTheory.NilChangeVar
theorem _root_.solution (ν : Measure E) [ν.IsAddHaarMeasure] (L : E ≃ₗ[ℝ] E) :
    ∃ c : NNReal, c ≠ 0 ∧ Measure.map L ν = c • ν := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  haveI : LocallyCompactSpace E := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  haveI : SecondCountableTopology E := e.toHomeomorph.isEmbedding.secondCountableTopology
  let L' : E ≃L[ℝ] E := L.toContinuousLinearEquiv
  haveI : (Measure.map L' ν).IsAddHaarMeasure := L'.isAddHaarMeasure_map ν
  refine ⟨Measure.addHaarScalarFactor (Measure.map L' ν) ν,
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul (Measure.map L' ν) ν
end GlobalTheory.CompanionTheory.NilChangeVar
