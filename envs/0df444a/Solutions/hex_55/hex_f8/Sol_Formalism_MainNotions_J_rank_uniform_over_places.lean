-- Prove2me | solution 1 for Formalism.MainNotions.J.rank_uniform_over_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:32:41.3693+00:00
-- url     : https://prove2.me/submissions/3ce4e3a7-d55c-4655-93d7-93085c18a810

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_40.hex_12.Thm_Formalism_MainNotions_J_dZ0_eq_D0_of_rankMj_of_thetaOnto
import Theorems.hex_99.hex_07.Thm_Formalism_MainNotions_J_rank_at_place_eq_of_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hM : RankMj D) (h : ∀ μ, ThetaOnto D μ) : Formalism.MainNotions.TwistedPlaces.adm3 L := by
  intro j hj w _
  rw [rank_at_place_eq_of_surjective L hM w (h _) j hj, dZ0_eq_D0_of_rankMj_of_thetaOnto L hM (h _) j hj]
end Formalism.MainNotions.J
