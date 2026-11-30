-- Prove2me | solution 1 for Formalism.MainNotions.J.rank_at_place_eq_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:59:33.888762+00:00
-- url     : https://prove2.me/submissions/5a14786c-5804-48dc-8d1d-bc07e90653d8

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_99.hex_7f.Thm_Formalism_MainNotions_J_finrank_Zj_of_injective
import Theorems.hex_de.hex_c0.Thm_Formalism_MainNotions_J_thetaT_injective_of_onto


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hM : RankMj D) (w : D.what₂.places.Pl)
    (h : ThetaOnto D (D.what₂.muTw w)) : ∀ j ∈ SizeData₂.lifts D, L.zeroSpaceRankAtPlace j w = D.what₂.D0 := by
  intro j hj
  unfold SizeData₂.zeroSpaceRankAtPlace
  rw [finrank_Zj_of_injective D.what₂ _ j (thetaT_injective_of_onto D.what₂ _ j (h j hj)), hM j hj]
end Formalism.MainNotions.J
