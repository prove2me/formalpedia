-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.rowLen_ydOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:00.757358+00:00
-- url     : https://prove2.me/submissions/74677f9b-731b-4463-8250-33e1198af680

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_06.hex_d7.Thm_Formalism_MainNotions_DIV_Inh_mem_ydOf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
theorem _root_.solution (f : ℕ → ℕ) (hf : Antitone f) (N : ℕ) (h0 : ∀ r, N ≤ r → f r = 0) (r : ℕ) :
    (ydOf f hf N).rowLen r = f r := by
  have key : ∀ c, c < (ydOf f hf N).rowLen r ↔ c < f r := by
    intro c
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_ydOf]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hr
    rw [h0 r (not_lt.1 hr)] at h
    exact absurd h (Nat.not_lt_zero _)
  apply le_antisymm
  · by_contra h
    exact absurd ((key _).1 (not_le.1 h)) (lt_irrefl _)
  · by_contra h
    exact absurd ((key _).2 (not_le.1 h)) (lt_irrefl _)
end Formalism.MainNotions.DIV.Inh
