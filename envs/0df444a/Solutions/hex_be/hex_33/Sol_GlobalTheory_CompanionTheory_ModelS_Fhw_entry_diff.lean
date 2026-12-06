-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.Fhw.entry_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:06.227603+00:00
-- url     : https://prove2.me/submissions/1f1ef05f-7395-4142-837c-0f0eea29aca9

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.Fhw
theorem _root_.solution {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] (i j : Fin n) (x : Mat n) :
    DifferentiableAt 𝕜 (fun y : Mat n => y i j) x := by
  have h : Differentiable 𝕜 (fun y : Mat n => y) := differentiable_id
  exact (differentiable_pi.1 (differentiable_pi.1 h i) j) x
end GlobalTheory.CompanionTheory.ModelS.Fhw
