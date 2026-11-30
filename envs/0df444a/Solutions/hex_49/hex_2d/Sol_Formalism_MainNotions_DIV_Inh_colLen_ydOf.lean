-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.colLen_ydOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:13.416423+00:00
-- url     : https://prove2.me/submissions/dd702204-aaec-4e81-8be9-0a6a46409fc6

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_06.hex_d7.Thm_Formalism_MainNotions_DIV_Inh_mem_ydOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (f : ℕ → ℕ) (hf : Antitone f) (N : ℕ) : (ydOf f hf N).colLen 0 ≤ N := by
  by_contra h
  have := (YoungDiagram.mem_iff_lt_colLen (μ := ydOf f hf N) (i := N) (j := 0)).2 (not_le.1 h)
  exact absurd ((mem_ydOf f hf N N 0).1 this).1 (lt_irrefl _)
end Formalism.MainNotions.DIV.Inh
