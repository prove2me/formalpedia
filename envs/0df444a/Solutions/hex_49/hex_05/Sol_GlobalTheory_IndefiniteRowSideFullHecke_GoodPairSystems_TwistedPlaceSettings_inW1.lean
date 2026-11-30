-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.TwistedPlaceSettings.inW1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:54:34.678147+00:00
-- url     : https://prove2.me/submissions/cd0f8b61-58e8-48bf-865d-00d7e4cd45cb

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Theorems.hex_c4.hex_2a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_twisted_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
variable (D : D7)
variable {D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
namespace TwistedPlaceSettings
theorem _root_.solution {twI : D.what₂.places.Pl → D.ntw.Tw} (h : TwistedPlaceSettings D twI) {w : D.what₂.places.Pl}
    (hw : Twisted D w) : D.ntw.NonzeroIndexPlace (twI w) := by
  rcases (h.1 w hw).2 with h1 | h1
  · exact ⟨w, hw, h1⟩
  · exact ⟨_, (twisted_conj w).2 hw, h1⟩
end TwistedPlaceSettings
end GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
