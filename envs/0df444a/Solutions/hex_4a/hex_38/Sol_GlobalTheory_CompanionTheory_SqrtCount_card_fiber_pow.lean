-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.card_fiber_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:18.657311+00:00
-- url     : https://prove2.me/submissions/e31c3e44-2c2f-456f-bf6c-a556be1e3d15

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
import Theorems.hex_72.hex_43.Thm_GlobalTheory_CompanionTheory_SqrtCount_card_fiber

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
theorem _root_.solution {p : ℕ} [NeZero p] {j k : ℕ} (hk : k ≤ j) (c : ZMod (p ^ k)) :
    (univ.filter (fun y : ZMod (p ^ j) =>
      ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) y = c)).card = p ^ (j - k) := by
  have h := card_fiber (pow_dvd_pow p hk) c
  have hpos : 0 < p ^ k := Nat.pos_of_ne_zero (NeZero.ne _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h, ← pow_add, Nat.sub_add_cancel hk]
end GlobalTheory.CompanionTheory.SqrtCount
