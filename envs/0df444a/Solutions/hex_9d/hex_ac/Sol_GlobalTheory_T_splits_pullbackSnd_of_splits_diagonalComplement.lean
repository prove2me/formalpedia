-- Prove2me | solution 1 for GlobalTheory.T.splits_pullbackSnd_of_splits_diagonalComplement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:42.185739+00:00
-- url     : https://prove2.me/submissions/71213687-dd07-4ba5-8c0d-1bfc50d86be6

import Mathlib
import Definitions.hex_6b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsPullbackSndOfSplitsDiagonalComplement
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_38.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsPullbackSndOfSplitsDiagonalComplementStatement
import Theorems.hex_75.hex_bd.Thm_GlobalTheory_EtC_Tr_splits_pullbackSnd_of_splits_diagComplHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Z X V : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (v : V ⟶ Z), GlobalTheory.EtC.Tr.Splits (GlobalTheory.EtC.Tr.diagComplHom f) v → GlobalTheory.EtC.Tr.Splits (pullback.snd f f) v := by
  first | exact @GlobalTheory.EtC.Tr.splits_pullbackSnd_of_splits_diagComplHom | exact GlobalTheory.EtC.Tr.splits_pullbackSnd_of_splits_diagComplHom | (intros; apply GlobalTheory.EtC.Tr.splits_pullbackSnd_of_splits_diagComplHom <;> assumption)
end _root_.GlobalTheory.T
