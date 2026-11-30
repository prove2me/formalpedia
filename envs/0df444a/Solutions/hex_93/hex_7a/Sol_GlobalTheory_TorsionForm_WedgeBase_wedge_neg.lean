-- Prove2me | solution 1 for GlobalTheory.TorsionForm.WedgeBase.wedge_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:49.600614+00:00
-- url     : https://prove2.me/submissions/33416445-468f-4748-932f-f75ae07b09fd

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_68.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.WedgeBase
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.WedgeBase
theorem _root_.solution (k : Fin m) (w : Ext m) : wedge k (-w) = -wedge k w := map_neg (wedgeLin k) w
end GlobalTheory.TorsionForm.WedgeBase
