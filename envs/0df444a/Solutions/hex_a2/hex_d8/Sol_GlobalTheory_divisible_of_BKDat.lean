-- Prove2me | solution 1 for GlobalTheory.divisible_of_BKDat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:02:56.237312+00:00
-- url     : https://prove2.me/submissions/145c15b7-154b-4206-bd47-3e1be4157a9e

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatum
import Theorems.hex_22.hex_9d.Thm_GlobalTheory_NgalDivisible_l_pow_smul_Z
import Theorems.hex_54.hex_ca.Thm_GlobalTheory_NgalDivisible_l_pow_smul_Y

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
namespace GlobalTheory
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ)
    (D : BKDat O K l e a ι η H), GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.Divisible D := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ η H D
  exact ⟨fun _ hw => NgalDivisible.l_pow_smul_Z D hw, fun _ hy => NgalDivisible.l_pow_smul_Y D hy⟩
end GlobalTheory
