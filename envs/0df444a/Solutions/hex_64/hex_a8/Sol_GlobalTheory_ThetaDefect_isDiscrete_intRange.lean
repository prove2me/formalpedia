-- Prove2me | solution 1 for GlobalTheory.ThetaDefect.isDiscrete_intRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:49.043916+00:00
-- url     : https://prove2.me/submissions/55021595-e939-43cc-b392-243550476e3e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaDefect
namespace GlobalTheory.ThetaDefect
theorem _root_.solution : IsDiscrete (Set.range fun n : ℤ => (n : ℂ)) := by
  have h0 : Topology.IsEmbedding (fun n : ℤ => (n : ℂ)) :=
    Complex.isometry_ofReal.isEmbedding.comp Int.isClosedEmbedding_coe_real.isEmbedding
  exact h0.isDiscrete_range
end GlobalTheory.ThetaDefect
