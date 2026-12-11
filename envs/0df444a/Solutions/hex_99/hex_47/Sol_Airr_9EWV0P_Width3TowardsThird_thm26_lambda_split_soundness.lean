-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm26_lambda_split_soundness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:28:50.386832+00:00
-- url     : https://prove2.me/submissions/27c75e76-12d5-4688-bf18-6789fed9fb80

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution
    (F1 F2 : Int → Prop) (A_min A_split S A : Int)
    (hAmin : A_min ≤ A) (_hAS : A ≤ S)
    (hL1 : ∀ x, A_split ≤ x → x ≤ S → F1 x)
    (hL2 : A_split < A_min ∨ (∀ x, A_min ≤ x → x ≤ A_split → F2 (S - x))) :
    F1 A ∨ F2 (S - A) := by
  by_cases hA : A_split ≤ A
  · exact Or.inl (hL1 A hA _hAS)
  · cases hL2 with
    | inl hempty => omega
    | inr hok => exact Or.inr (hok A hAmin (by omega))
