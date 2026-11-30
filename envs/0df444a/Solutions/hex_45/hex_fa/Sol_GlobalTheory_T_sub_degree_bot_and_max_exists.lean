-- Prove2me | solution 1 for GlobalTheory.T.sub_degree_bot_and_max_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:47:44.314051+00:00
-- url     : https://prove2.me/submissions/c74630f2-7f48-4fbb-9011-797d70f7d9d6

import Mathlib
import Definitions.hex_c6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExists
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
import Theorems.hex_22.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubdegMax_subDeg_max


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
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V), IsBun C L → subDeg C L ⊥ = 0 ∧ ∃ W₀ : Submodule K V, ∀ W : Submodule K V, subDeg C L W ≤ subDeg C L W₀ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax.subDeg_max | exact GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax.subDeg_max | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax.subDeg_max <;> assumption)
end _root_.GlobalTheory.T
