-- Prove2me | solution 1 for GlobalTheory.OtherLoss.nP_le_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:19:11.422371+00:00
-- url     : https://prove2.me/submissions/33c22a07-055d-4deb-85d2-d71a8b617c44

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G
namespace GlobalTheory.OtherLoss
theorem _root_.solution (D : D7) (p : ℕ) : nP D p ≤ D.R.f := by
  have h : ∀ y : HH D, addOrderOf y ≤ D.R.n := fun y => by
    have := addOrderOf_le_card_univ (x := y)
    rwa [D.R.card_A] at this
  unfold nP Ranks.f
  split
  · exact Nat.mul_le_mul_left 2 (h _)
  · have := h (hP D p)
    omega
end GlobalTheory.OtherLoss
