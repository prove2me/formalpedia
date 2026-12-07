-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareRootCount.rr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:03.583697+00:00
-- url     : https://prove2.me/submissions/28d612c0-49b6-495f-9c2b-04364b55ba4a

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_CompanionTheory_SquareRootCount_rootSum_eq
import Theorems.hex_66.hex_50.Thm_GlobalTheory_CompanionTheory_SquareRootCount_rr_eq_rootSum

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
theorem _root_.solution : Ad3.S.N1 := fun n d hd => by
  rw [rr_eq_rootSum]
  exact rootSum_eq n hd
end GlobalTheory.CompanionTheory.SquareRootCount
