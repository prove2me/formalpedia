-- Prove2me | solution 1 for GlobalTheory.InertCompare.plEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:30.094129+00:00
-- url     : https://prove2.me/submissions/4ed93ae7-eb3b-428d-973e-63922f512ccc

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open GlobalTheory GlobalTheory.InertCompare
namespace GlobalTheory.InertCompare
theorem _root_.solution (D : D7) (z : Bool × HH D) : plEquiv D z = tauPl D z := rfl
end GlobalTheory.InertCompare
