-- Prove2me | solution 1 for GlobalTheory.T.quotientInvariantMeasure_exists_unique_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:36.00134+00:00
-- url     : https://prove2.me/submissions/96532b5c-e6ed-41dd-b270-43c79f0727a7

import Mathlib
import Definitions.hex_ec.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientInvariantMeasureExistsUniqueUnimodular
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientInvariantMeasureExistsUniqueUnimodularStatement
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_Proof_quotientInvariantMeasure_exists_unique_unimodular_invariantMeasureClause


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : InvariantMeasureClause := by
  first | exact @GlobalTheory.Proof.quotientInvariantMeasure_exists_unique_unimodular.invariantMeasureClause | exact GlobalTheory.Proof.quotientInvariantMeasure_exists_unique_unimodular.invariantMeasureClause | (intros; apply GlobalTheory.Proof.quotientInvariantMeasure_exists_unique_unimodular.invariantMeasureClause <;> assumption)
end _root_.GlobalTheory.T
