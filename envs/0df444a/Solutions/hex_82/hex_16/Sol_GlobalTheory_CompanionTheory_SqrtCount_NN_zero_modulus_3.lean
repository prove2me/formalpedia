-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SqrtCount.NN_zero_modulus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:29.490095+00:00
-- url     : https://prove2.me/submissions/0b253572-9b60-4d52-861c-2f83b0b49153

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
theorem solution (n : ℤ) : Ad3.S.NN n 0 = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Ad3.S.NN; first | rfl | omega | ring | norm_num | simp_all | grind)
