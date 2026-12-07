-- Prove2me | solution 1 for GlobalTheory.NRows.Model.goodIdempotent_of_goodProjector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:47.105345+00:00
-- url     : https://prove2.me/submissions/2945b87c-f1ba-4b62-8df0-345f2c3c79c6

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.NRows.Model
theorem _root_.solution {D : D7} (h : ArithmeticCylinders.Conclusion4 D) : GoodIdempotentFixesLocalisationForms D :=
  fun i σ' F hF hg => (h.2.2.2.2.1 _ _ (D.nd.j_range i).1 (D.nd.j_range i).2 σ' F hF).1 hg
end GlobalTheory.NRows.Model
