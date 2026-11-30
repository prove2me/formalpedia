-- Prove2me | solution 1 for GlobalTheory.Core.Rk.MIMap.miKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:15.503126+00:00
-- url     : https://prove2.me/submissions/1822ac32-bb06-4fcc-9971-1ef467664764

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
namespace MIMap
theorem _root_.solution {Θ : Desc D u} (h : MIMap D u Θ) : MIKer D u Θ := by
  obtain ⟨s, l, FF, hl, hi, h⟩ := h
  refine ⟨FF, hi, fun φ h0 F => ?_⟩
  have h1 := h φ F
  rw [h0, LinearMap.zero_apply, mul_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hl
end MIMap
end GlobalTheory.Core.Rk
