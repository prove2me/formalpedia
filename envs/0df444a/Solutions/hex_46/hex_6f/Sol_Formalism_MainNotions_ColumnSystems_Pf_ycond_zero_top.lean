-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ycond_zero_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:48.04911+00:00
-- url     : https://prove2.me/submissions/935a477c-df06-475f-aa7a-5952c493965a

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_01.hex_44.Thm_Formalism_MainNotions_ColumnSystems_Pf_chWt_zero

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
variable {K : Type} [Field K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (M : WithTop ℤ) (h : (0 : WithTop ℤ) ≤ M) :
    YCond K (r := r) LL 0 M = ⊤ := by
  refine le_antisymm le_top (le_sSup ⟨?_, fun c d x _ => Submodule.mem_top⟩)
  intro x _
  rw [MvPolynomial.mem_restrictSupport_iff]
  intro m _
  show ((chWt LL 0 0 m : ℤ) : WithTop ℤ) ≤ M
  rw [chWt_zero]
  exact_mod_cast h
end Formalism.MainNotions.ColumnSystems.Pf
