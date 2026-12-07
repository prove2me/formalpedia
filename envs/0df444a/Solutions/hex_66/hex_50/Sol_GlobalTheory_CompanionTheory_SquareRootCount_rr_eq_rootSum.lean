-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareRootCount.rr_eq_rootSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:26.892484+00:00
-- url     : https://prove2.me/submissions/112ecaf4-c4cc-4dd4-acc5-4c6fbc2c0a0f

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount
namespace GlobalTheory.CompanionTheory.SquareRootCount
theorem _root_.solution (n : ℤ) (d : ℕ) : Ad3.S.RR n d = rootSum n d := by
  unfold Ad3.S.RR rootSum Ad3.S.GS
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun r _ => ?_
  unfold Ad3.S.ee addCharAt
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.SquareRootCount
