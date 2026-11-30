-- Prove2me | solution 1 for GlobalTheory.Core.Rk.OntoAll.ontoP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:50.221742+00:00
-- url     : https://prove2.me/submissions/8e3db928-07aa-4f2b-b639-a3c0fbab0b0c

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace OntoAll
theorem _root_.solution {Θ : Desc D u} (h : OntoAll D u Θ) : OntoP D u Θ := by
  intro x hx
  obtain ⟨F, hF⟩ := h (D.s.Pu u x)
  have h1 := hx F
  rw [hF] at h1
  exact inner_self_eq_zero.1 h1
end OntoAll
end GlobalTheory.Core.Rk
