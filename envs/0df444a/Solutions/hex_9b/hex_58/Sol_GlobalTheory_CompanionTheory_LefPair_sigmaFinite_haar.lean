-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LefPair.sigmaFinite_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:29.840153+00:00
-- url     : https://prove2.me/submissions/a832265b-04da-4b12-acec-05f86f050a5f

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_9b.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
import Theorems.hex_45.hex_02.Thm_GlobalTheory_CompanionTheory_LefPair_locallyCompact_GL
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_CompanionTheory_LefPair_secondCountable_GL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open GlobalTheory.BCT Formalism.BasicNotions
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LefPair
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ)
namespace GlobalTheory.CompanionTheory.LefPair
theorem _root_.solution [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)]
    (ν : Measure (GL (Fin n) ℂ)) [ν.IsHaarMeasure] : SigmaFinite ν := by
  have := locallyCompact_GL n
  have := secondCountable_GL n
  have : SigmaCompactSpace (GL (Fin n) ℂ) := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact Measure.IsHaarMeasure.sigmaFinite ν
end GlobalTheory.CompanionTheory.LefPair
