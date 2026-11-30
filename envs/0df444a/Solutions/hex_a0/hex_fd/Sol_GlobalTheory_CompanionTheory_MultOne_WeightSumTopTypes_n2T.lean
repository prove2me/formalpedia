-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.n2T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:01:34.263451+00:00
-- url     : https://prove2.me/submissions/90692062-8d96-414e-8d78-2f073d9873f6

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
import Definitions.hex_9a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_N2TopReal
import Theorems.hex_f2.hex_a3.Thm_GlobalTheory_CompanionTheory_MultOne_WeightSumTopTypes_nsq_eq
import Theorems.hex_3e.hex_42.Thm_GlobalTheory_CompanionTheory_MultOne_WeightSumTopTypes_mem_topTypes
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_nsq_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes
theorem _root_.solution : PositivityTheory.RgBcC.RealD.SecondTypeWeightsShorter := by
  unfold PositivityTheory.RgBcC.RealD.SecondTypeWeightsShorter
  intro m lam hlam lev hl ν h
  refine ⟨GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.mem_topTypes hl h, ?_⟩
  rw [GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.nsq_eq, GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.nsq_eq]
  exact GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.nsq_lt m lam hlam lev hl ν h
end GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes
