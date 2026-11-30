-- Prove2me | solution 1 for Formalism.MainNotions.Pk.EvL.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:47.398037+00:00
-- url     : https://prove2.me/submissions/70de2c77-b35d-4805-87d0-3bdf1fb6e9c1

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_e4.hex_bd.Def_Formalism_SharpRestriction_SmoothDesignExistence_EvSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
namespace EvL
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {P Q : ∀ x, Fm.x1 < x → Fm.Ix x → Prop} (hP : EvL Fm P)
    (h : ∀ x hx i, P x hx i → Q x hx i) : EvL Fm Q := by
  obtain ⟨a, ha⟩ := hP
  exact ⟨a, fun x hx h1 i => h x h1 i (ha x hx h1 i)⟩
end EvL
end Formalism.MainNotions.Pk
