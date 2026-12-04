-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.dg_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:50.646482+00:00
-- url     : https://prove2.me/submissions/f84c58e6-8dd7-4758-82c5-ecab50c975ce

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution : Function.Injective (dg (H := H)) := fun _ _ h => congrArg Prod.fst h
end GlobalTheory.CompanionTheory.OrbitCount
