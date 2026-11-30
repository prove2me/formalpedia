-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.exists_trunc_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:56:36.48655+00:00
-- url     : https://prove2.me/submissions/4a7a1b9c-f613-4ecb-b412-57c6077693cf

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (f : PowerSeries O) (N : ℕ) :
    ∃ g, f = (trunc N f : PowerSeries O) + X ^ N * g := by
  have h : X ^ N ∣ f - (trunc N f : PowerSeries O) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_coe_trunc_of_lt hm, sub_self]
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [← hg]; ring⟩
end Formalism.MainNotions.UnusedSlot80.LG
