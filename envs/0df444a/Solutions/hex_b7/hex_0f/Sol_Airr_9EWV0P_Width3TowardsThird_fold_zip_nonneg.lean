-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.fold_zip_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:31:14.179436+00:00
-- url     : https://prove2.me/submissions/f16fdc58-79b8-46e7-99c2-b87ebed32792

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P
import Theorems.hex_40.hex_52.Thm_Airr_9EWV0P_Width3TowardsThird_fold_shift_add

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution : ∀ (ws cs : List Int),
    (∀ w ∈ ws, 0 ≤ w) → (∀ c ∈ cs, 0 ≤ c) →
    0 ≤ (List.zipWith (· * ·) ws cs).foldl (· + ·) 0 := by
  intro ws
  induction ws with
  | nil => intro cs _ _; simp [List.zipWith]
  | cons u us ih =>
    intro cs hu hc
    cases cs with
    | nil => simp [List.zipWith]
    | cons v vs =>
      simp only [List.zipWith, List.foldl]
      rw [fold_shift_add, Int.zero_add]
      have h1 : 0 ≤ u * v := Int.mul_nonneg (hu u (by simp)) (hc v (by simp))
      have h2 := ih vs (fun x hx => hu x (by simp [hx])) (fun x hx => hc x (by simp [hx]))
      omega
