-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.chain_of_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:57.816191+00:00
-- url     : https://prove2.me/submissions/703f51d0-ce6a-484e-b216-8aa0c08222e4

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {N r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (P : PPath r N (⟨LL.vec⟩ : Letters (Fin N)) LL.deg) : IsChain LL P.mu := by
  refine ⟨P.zero, fun i => ?_⟩
  have h2 := P.step i
  by_cases hv : LL.vec i = true
  · rw [if_pos (show (⟨LL.vec⟩ : Letters (Fin N)).vec i = true from hv)] at h2
    rw [if_pos hv]; exact strip_iff.2 h2
  · rw [if_neg (show ¬ (⟨LL.vec⟩ : Letters (Fin N)).vec i = true from hv)] at h2
    rw [if_neg hv]; exact strip_iff.2 h2
end Formalism.MainNotions.ColumnSystems.Pf
