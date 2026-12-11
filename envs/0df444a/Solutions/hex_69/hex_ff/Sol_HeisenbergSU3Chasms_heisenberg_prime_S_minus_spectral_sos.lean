-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_prime_S_minus_spectral_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:04:40.517828+00:00
-- url     : https://prove2.me/submissions/450677b0-2a19-46cb-97b0-0b864e72a08b

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_ca.hex_45.Thm_HeisenbergSU3Chasms_lagrange_sum_identity
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg
import Theorems.hex_d7.hex_54.Thm_HeisenbergSU3Chasms_sumN_double_nonneg

open HeisenbergSU3Chasms

theorem solution (m : Nat) (v : Nat → Rat) :
    let p : Rat := (m : Rat) + 1
    let quadSminus : Rat := ((p + 2) / 2) * sumN m (fun i => v i * v i) - 2 * (sumN m v) * (sumN m v)
    let bound : Rat := (-3 * (p - 2) / 2) * sumN m (fun i => v i * v i)
    0 ≤ quadSminus - bound := by
  intro p quadSminus bound
  have hlag := lagrange_sum_identity m v
  have hnonneg : 0 ≤ sumN m (fun i => sumN m (fun j => (v i - v j) * (v i - v j))) :=
    sumN_double_nonneg m _ (fun i j _ _ => rat_sq_nonneg (v i - v j))
  have hdiff : quadSminus - bound =
      sumN m (fun i => sumN m (fun j => (v i - v j) * (v i - v j))) := by
    dsimp only [quadSminus, bound, p]
    rw [hlag]
    grind
  rw [hdiff]
  exact hnonneg
