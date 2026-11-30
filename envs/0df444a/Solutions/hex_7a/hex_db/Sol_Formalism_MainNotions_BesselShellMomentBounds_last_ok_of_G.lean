-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.last_ok_of_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:16.188011+00:00
-- url     : https://prove2.me/submissions/01e6e745-ec18-47a7-8a3f-4b613e8bcc29

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_66.hex_70.Thm_Formalism_MainNotions_BesselShellMomentBounds_last_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {r : ℕ} (T T' : ℝ) (γ : Point ℂ (r + 1)) (hG : 0 ≤ Gpt T T' γ) (t : ℂ)
    (h : γ.1.getLast? = some (t, 1)) : T * T' ≤ Complex.normSq t := by
  obtain ⟨h1, h2⟩ := last_block γ t h
  unfold Gpt at hG
  rw [h1, Complex.normSq_mul] at hG
  have hp : 0 < Complex.normSq (leadMinor (ptMat γ) r (Nat.le_succ r)) := Complex.normSq_pos.2 h2
  have : 0 ≤ Complex.normSq (leadMinor (ptMat γ) r (Nat.le_succ r)) * (Complex.normSq t - T * T') := by
    nlinarith
  have := nonneg_of_mul_nonneg_right this hp
  linarith
end Formalism.MainNotions.BesselShellMomentBounds
