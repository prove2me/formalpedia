-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.cast_sq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:21.921486+00:00
-- url     : https://prove2.me/submissions/698a7798-d879-45f0-aeb8-411b23b77a6a

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount
namespace GlobalTheory.CompanionTheory.SqrtCount
theorem _root_.solution (N : ℕ) (a n : ℤ) :
    (a : ZMod N) ^ 2 = (n : ZMod N) ↔ (N : ℤ) ∣ a ^ 2 - n := by
  rw [← CharP.intCast_eq_zero_iff (ZMod N) N, Int.cast_sub, Int.cast_pow, sub_eq_zero]
end GlobalTheory.CompanionTheory.SqrtCount
