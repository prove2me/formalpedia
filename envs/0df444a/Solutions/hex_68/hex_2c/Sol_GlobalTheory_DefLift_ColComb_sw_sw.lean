-- Prove2me | solution 1 for GlobalTheory.DefLift.ColComb.sw_sw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:08.239626+00:00
-- url     : https://prove2.me/submissions/6706a30d-8c63-4679-b406-c275539484f2

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree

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
theorem _root_.solution (v : ι × Fin m × Fin n) : sw ι n m (sw ι m n v) = v := rfl
end GlobalTheory.DefLift.ColComb
