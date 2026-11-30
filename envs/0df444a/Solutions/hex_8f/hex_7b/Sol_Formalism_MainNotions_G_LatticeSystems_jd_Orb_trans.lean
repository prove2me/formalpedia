-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jd_Orb_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:38:04.323741+00:00
-- url     : https://prove2.me/submissions/47732804-360f-48f0-93f8-242fd1ce5334

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (i : G.comp) {L L' L'' : G.P.Tup} (h : jd_Orb G i L L')
    (h' : jd_Orb G i L' L'') : jd_Orb G i L L'' := by
  obtain ⟨γ, rfl⟩ := h
  obtain ⟨γ', rfl⟩ := h'
  exact ⟨γ' * γ, by rw [jd_smul_mul]⟩
end Formalism.MainNotions.G.LatticeSystems
