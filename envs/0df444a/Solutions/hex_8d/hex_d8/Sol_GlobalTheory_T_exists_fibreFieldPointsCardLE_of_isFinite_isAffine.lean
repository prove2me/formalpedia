-- Prove2me | solution 1 for GlobalTheory.T.exists_fibreFieldPointsCardLE_of_isFinite_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:35:22.028653+00:00
-- url     : https://prove2.me/submissions/3e003fb1-8bd1-41b6-9caf-b128fe9b7c21

import Mathlib
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_95.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffineStatement
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_EtC_Tr_finite_fibrePointsLE_of_isAffine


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
theorem _root_.solution : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [IsAffine X], ∃ n, GlobalTheory.EtC.Tr.FibrePointsLE f n := by
  first | (exact @GlobalTheory.EtC.Tr.finite_fibrePointsLE_of_isAffine) | (exact GlobalTheory.EtC.Tr.finite_fibrePointsLE_of_isAffine) | (intros; apply GlobalTheory.EtC.Tr.finite_fibrePointsLE_of_isAffine  <;> assumption)
end _root_.GlobalTheory.T
