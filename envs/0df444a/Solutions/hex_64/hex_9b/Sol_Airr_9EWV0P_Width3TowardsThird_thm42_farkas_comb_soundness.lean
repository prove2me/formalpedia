-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm42_farkas_comb_soundness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:32:21.409387+00:00
-- url     : https://prove2.me/submissions/26f9553f-a1b2-4039-9007-594883a66686

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P
import Theorems.hex_40.hex_52.Thm_Airr_9EWV0P_Width3TowardsThird_fold_shift_add

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution : ∀ (cs ps : List Int),
    (∀ c ∈ cs, 0 ≤ c) →
    (∀ p ∈ ps, p ≤ 0) →
    (List.zipWith (· * ·) cs ps).foldl (· + ·) 0 ≤ 0 := by
  intro cs
  induction cs with
  | nil => intro ps _ _; simp [List.zipWith]
  | cons c cs' ih =>
    intro ps hc hp
    cases ps with
    | nil => simp [List.zipWith]
    | cons p ps' =>
      simp only [List.zipWith, List.foldl]
      rw [fold_shift_add, Int.zero_add]
      have hc0 : 0 ≤ c := hc c (by simp)
      have hp0 : p ≤ 0 := hp p (by simp)
      have hcp : c * p ≤ 0 := by
        have hneg : 0 ≤ c * (-p) := Int.mul_nonneg hc0 (by omega)
        rw [Int.mul_neg] at hneg; omega
      have htail := ih ps' (fun x hx => hc x (by simp [hx])) (fun x hx => hp x (by simp [hx]))
      omega
