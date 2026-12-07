-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.v_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:48.30563+00:00
-- url     : https://prove2.me/submissions/7a70afe6-dd58-4c02-8596-8b992231699e

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_37.hex_af.Thm_GlobalTheory_CompanionTheory_HalfIntPR_u_ne
import Theorems.hex_58.hex_fd.Thm_GlobalTheory_CompanionTheory_HalfIntPR_v_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution {Y : ℝ} (hY : 0 < Y) (T : ℝ) : ((Y : ℂ) + I * (T : ℂ)) ≠ 0 := by
  rw [v_eq]; exact (map_ne_zero _).2 (u_ne hY T)
end GlobalTheory.CompanionTheory.HalfIntPR
