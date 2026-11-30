-- Prove2me | solution 1 for GlobalTheory.MomDisc.deriv_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:36:33.298799+00:00
-- url     : https://prove2.me/submissions/88679d50-db1d-4185-8dcb-dd0deb69cc4c

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq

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
theorem _root_.solution (P : PeriodPair) {w : ℂ} (h : 2 * w ∈ P.lattice) : P.derivWeierstrassP w = 0 := by
  have h1 : P.derivWeierstrassP (w - 2 * w) = P.derivWeierstrassP w :=
    P.derivWeierstrassP_sub_coe w ⟨2 * w, h⟩
  rw [show w - 2 * w = -w by ring, P.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2
end GlobalTheory.MomDisc
