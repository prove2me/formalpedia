-- Prove2me | solution 1 for Formalism.MainNotions.TwConjAt.twI_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:39:42.176852+00:00
-- url     : https://prove2.me/submissions/52351a86-e9ed-4664-96f1-eec85fb13265

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions
namespace TwConjAt
theorem _root_.solution {D : D7} {C : NChoice D} (h : TwConjAt D C) (w : D.what₂.places.Pl)
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) : C.twI (D.what₂.places.conj w) = C.twI w :=
  congrArg Sigma.fst (h w hw).1
end TwConjAt
end Formalism.MainNotions
