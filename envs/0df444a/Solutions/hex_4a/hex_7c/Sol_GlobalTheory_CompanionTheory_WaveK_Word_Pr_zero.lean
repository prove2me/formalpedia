-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveK.Word.Pr.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:14:16.948048+00:00
-- url     : https://prove2.me/submissions/a7d9e0d1-2ba3-4083-a8f3-81db40a7f765

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Theorems.hex_7c.hex_1c.Thm_GlobalTheory_CompanionTheory_WaveK_Word_Cl_zero
import Theorems.hex_7e.hex_b3.Thm_GlobalTheory_CompanionTheory_WaveK_Word_Iop_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Word
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {μ} {φ : Mat n → V}
namespace GlobalTheory.CompanionTheory.WaveK.Word
namespace Pr
theorem _root_.solution : Pr μ φ (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun K _ => ⟨Cl.zero, fun x _ => ?_⟩⟩
  have e : lift (fun _ => (0 : Mat n → (V →L[ℂ] V))) K = 0 := rfl
  rw [e, Iop_zero]
end Pr
end GlobalTheory.CompanionTheory.WaveK.Word
