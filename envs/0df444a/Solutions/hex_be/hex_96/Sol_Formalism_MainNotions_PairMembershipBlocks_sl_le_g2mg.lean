-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.sl_le_g2mg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:04.05995+00:00
-- url     : https://prove2.me/submissions/f35544a0-0e10-41be-938c-823e43c6c347

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (p n' : ℕ) [NeZero n'] (r K : ℕ) (F : Frames n' r) (deg : Fin n' → ℕ) (mS : ℕ) (Y : ℝ) (j x : ℤ) :
    (mS : ℤ) + sl p F deg Y (r + K) j x ≤ g2mg p n' r K F deg mS Y j x := by
  unfold sl g2mg Bo levDeg
  rw [show Y * (((r + K : ℕ) : ℝ)) ^ 2 = (((r + K : ℕ) : ℝ)) ^ 2 * Y from mul_comm _ _]
  have h1 := Int.self_le_toNat
    ⌊(deg (posOf n' (F.oldest j x)) : ℝ) / (p : ℝ) ^ F.dist j (F.oldest j x) / ((((r + K : ℕ) : ℝ)) ^ 2 * Y)⌋
  rw [Int.floor_toNat] at h1
  omega
end Formalism.MainNotions.PairMembershipBlocks
