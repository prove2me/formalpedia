-- Prove2me | solution 1 for TrifferentV2.sumNat_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:28:03.935678+00:00
-- url     : https://prove2.me/submissions/204ec731-f989-45c3-ac14-262470b4d287

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp [sumNat, ih, Nat.succ_mul]
    omega
