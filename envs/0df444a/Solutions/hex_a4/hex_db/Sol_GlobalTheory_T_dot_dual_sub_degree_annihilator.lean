-- Prove2me | solution 1 for GlobalTheory.T.dot_dual_sub_degree_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:02:32.435915+00:00
-- url     : https://prove2.me/submissions/e28f8d4e-df41-46c2-b509-1747e59698b5

import Mathlib
import Definitions.hex_a4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilator
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_57.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilatorStatement
import Theorems.hex_bd.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Crv_subDeg_dotDual_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (d : ℕ) (L : C.I → AddSubgroup (Fin d → K)) (W X : Submodule K (Fin d → K)), IsBun C L → (∀ u, u ∈ W ↔ ∀ φ ∈ X, u ⬝ᵥ φ = 0) → subDeg C (dotDual C L) X = deg C (dotDual C L) + subDeg C L W := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.subDeg_dotDual_orth | exact GlobalTheory.CompanionTheory.Ar.Crv.subDeg_dotDual_orth | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.subDeg_dotDual_orth <;> assumption)
end _root_.GlobalTheory.T
