-- Prove2me | solution 1 for TrifferentV2.sumNat_countP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:28:48.579175+00:00
-- url     : https://prove2.me/submissions/4b951945-d4ba-43d7-9146-2f8d11d4c791

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution {α : Type} (l : List α) (p : α → Bool) :
    sumNat l (fun x => if p x then 1 else 0) = l.countP p := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [sumNat, List.countP_cons, ih]
    cases p a <;> simp <;> omega
