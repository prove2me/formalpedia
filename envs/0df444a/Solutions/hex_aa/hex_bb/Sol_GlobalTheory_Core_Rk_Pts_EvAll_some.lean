-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.EvAll.some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:17.209809+00:00
-- url     : https://prove2.me/submissions/57cb86da-8dde-451f-9bd9-d26132967178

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
theorem _root_.solution {F : Pts} {Q : ℝ → ∀ D : D7, D.what₂.Word → Prop} (h : F.EvAll Q) : F.EvSome Q :=
  let ⟨x₀, h⟩ := h; ⟨x₀, fun x hx i => ⟨(F.D x i).u₀, h x hx i _⟩⟩
end EvAll
end GlobalTheory.Core.Rk.Pts
