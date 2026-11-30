-- Prove2me | solution 1 for Formalism.MainNotions.Pk.EvD.toL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:41.096876+00:00
-- url     : https://prove2.me/submissions/875da7a3-7a64-4969-b146-232be41c831b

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
namespace EvD
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {P : D7 → Prop} (h : EvD Fm P) : EvL Fm fun x _ i => P (Fm.D x i) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun x hx _ i => ha x hx i⟩
end EvD
end Formalism.MainNotions.Pk
