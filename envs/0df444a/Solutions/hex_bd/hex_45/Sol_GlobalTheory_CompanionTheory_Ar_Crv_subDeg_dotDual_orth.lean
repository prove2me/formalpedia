-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.subDeg_dotDual_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:31.468138+00:00
-- url     : https://prove2.me/submissions/7d2c2f51-406b-4bac-8db7-5621ffd90d17

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Definitions.hex_a4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilator
import Theorems.hex_c7.hex_08.Thm_PositivityTheory_HtPt_Ch_subdeg_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (d : ℕ) (L : C.I → AddSubgroup (Fin d → K)) (W X : Submodule K (Fin d → K)), IsBun C L → (∀ u, u ∈ W ↔ ∀ φ ∈ X, u ⬝ᵥ φ = 0) → subDeg C (dotDual C L) X = deg C (dotDual C L) + subDeg C L W :=
  PositivityTheory.HtPt.Ch.subdeg_orth
end GlobalTheory.CompanionTheory.Ar.Crv
