-- Prove2me | solution 1 for GlobalTheory.LiftPole.isOpen_re_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:20.290172+00:00
-- url     : https://prove2.me/submissions/687a1225-11f8-4378-92df-1c1eb306f8be

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
namespace GlobalTheory.LiftPole
theorem _root_.solution (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re
end GlobalTheory.LiftPole
