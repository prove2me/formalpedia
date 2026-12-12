-- Prove2me | solution 1 for UnconditionalPebbling.natSum_weighted_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:58:52.311942+00:00
-- url     : https://prove2.me/submissions/dbe1dece-0cea-41b8-9e88-9bd1f0fc2626

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_16.hex_2c.Thm_UnconditionalPebbling_natSum_add
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single

open UnconditionalPebbling

theorem solution {n u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (c w : Nat → Nat) (hcu : 2 ≤ c u) :
    natSum n (fun i => w i * (if i = u then c u - 2 else if i = v then c v + 1 else c i)) +
      2 * w u =
    natSum n (fun i => w i * c i) + w v := by
  let c' : Nat → Nat := fun i => if i = u then c u - 2 else if i = v then c v + 1 else c i
  have h1 : natSum n (fun i => w i * c' i) + natSum n (fun i => if i = u then 2 * w u else 0) =
      natSum n (fun i => w i * c i) + natSum n (fun i => if i = v then w v else 0) := by
    rw [← natSum_add, ← natSum_add]
    apply natSum_congr; intro i _
    by_cases hiu : i = u
    · rw [hiu]
      simp only [c', ↓reduceIte, huv, Nat.add_zero]
      have hmul : w u * (c u - 2) + w u * 2 = w u * c u := by
        rw [← Nat.mul_add]; congr 1; omega
      have hcomm : 2 * w u = w u * 2 := Nat.mul_comm 2 (w u)
      omega
    · by_cases hiv : i = v
      · rw [hiv]
        simp only [c', huv.symm, ↓reduceIte, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      · simp [c', hiu, hiv]
  rw [natSum_single n u (2 * w u) hu, natSum_single n v (w v) hv] at h1
  exact h1
