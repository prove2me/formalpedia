-- Prove2me | solution 1 for GlobalTheory.DefLift.ColComb.sw_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:40.695491+00:00
-- url     : https://prove2.me/submissions/8782b64d-9fc6-422d-bb34-b02da94aa00b

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
import Theorems.hex_68.hex_2c.Thm_GlobalTheory_DefLift_ColComb_sw_sw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ColComb
variable {ι : Type} {m n : ℕ}
namespace GlobalTheory.DefLift.ColComb
theorem _root_.solution : Function.Injective (sw ι m n) := Function.LeftInverse.injective sw_sw
end GlobalTheory.DefLift.ColComb
