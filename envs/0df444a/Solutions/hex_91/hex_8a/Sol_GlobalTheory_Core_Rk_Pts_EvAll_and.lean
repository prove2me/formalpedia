-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.EvAll.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:13.855136+00:00
-- url     : https://prove2.me/submissions/4833b2df-199d-4395-aae7-1c44708acc76

import Mathlib
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn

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
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
namespace GlobalTheory.Core.Rk.Pts
namespace EvAll
theorem _root_.solution {F : Pts} {Q Q' : ℝ → ∀ D : D7, D.what₂.Word → Prop} (h : F.EvAll Q) (h' : F.EvAll Q') :
    F.EvAll fun x D u => Q x D u ∧ Q' x D u :=
  let ⟨a, h⟩ := h; let ⟨b, h'⟩ := h'
  ⟨max a b, fun x hx i u => ⟨h x (le_trans (le_max_left _ _) hx) i u, h' x (le_trans (le_max_right _ _) hx) i u⟩⟩
end EvAll
end GlobalTheory.Core.Rk.Pts
