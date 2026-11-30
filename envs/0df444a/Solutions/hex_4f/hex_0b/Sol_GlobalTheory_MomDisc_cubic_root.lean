-- Prove2me | solution 1 for GlobalTheory.MomDisc.cubic_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:10.477493+00:00
-- url     : https://prove2.me/submissions/27befcfd-b595-45d1-b618-ae7d494c74ed

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
import Theorems.hex_bd.hex_cc.Thm_GlobalTheory_MomDisc_deriv_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
namespace GlobalTheory.MomDisc
theorem _root_.solution (P : PeriodPair) {w : ℂ} (h2 : 2 * w ∈ P.lattice) (hw : w ∉ P.lattice) :
    4 * P.weierstrassP w ^ 3 - P.g₂ * P.weierstrassP w - P.g₃ = 0 := by
  rw [← P.derivWeierstrassP_sq w hw, deriv_half P h2]
  ring
end GlobalTheory.MomDisc
