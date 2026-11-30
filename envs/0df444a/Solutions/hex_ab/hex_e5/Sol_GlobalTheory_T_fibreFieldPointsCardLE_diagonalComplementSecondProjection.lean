-- Prove2me | solution 1 for GlobalTheory.T.fibreFieldPointsCardLE_diagonalComplementSecondProjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:08.678117+00:00
-- url     : https://prove2.me/submissions/c551d12d-ae11-470a-9e4d-f6b994c72fb6

import Mathlib
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPr
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_79.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPrStatement
import Theorems.hex_b1.hex_3e.Thm_GlobalTheory_EtC_Tr_fibrePointsLE_diagComplHom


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
theorem _root_.solution : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (n : ℕ), GlobalTheory.EtC.Tr.FibrePointsLE f (n + 1) → GlobalTheory.EtC.Tr.FibrePointsLE (GlobalTheory.EtC.Tr.diagComplHom f) n := by
  first | (exact @GlobalTheory.EtC.Tr.fibrePointsLE_diagComplHom) | (exact GlobalTheory.EtC.Tr.fibrePointsLE_diagComplHom) | (intros; apply GlobalTheory.EtC.Tr.fibrePointsLE_diagComplHom  <;> assumption)
end _root_.GlobalTheory.T
