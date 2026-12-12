-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hammingOdd_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:20:14.484489+00:00
-- url     : https://prove2.me/submissions/a0976d8f-73dd-4fb3-9cbc-97a4083268f2

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_17.hex_e6.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_binomNat_mul_fact
import Theorems.hex_80.hex_e8.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_add
import Theorems.hex_18.hex_ba.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_fallFact
import Theorems.hex_d1.hex_fb.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_mul
import Theorems.hex_c2.hex_ea.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_scale
import Theorems.hex_5b.hex_a9.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_sub
import Theorems.hex_2d.hex_59.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_trim

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (r t : Nat) :
    let j := r + t
    evalPoly (hammingOddDiffPoly r) (t : Int) =
      (factNat r : Int) *
        (((powNat 2 r : Int) *
          ((binomNat j r : Int) * (2 * (j : Int) + 1) + (binomNat (2 * j + 1) r : Int))) -
         (2 * (j : Int) + 2) * (binomNat (2 * j + 1) r : Int)) := by
  dsimp only
  unfold hammingOddDiffPoly
  rw [evalPoly_trim, evalPoly_sub, evalPoly_scale, evalPoly_add,
      evalPoly_mul, evalPoly_mul, evalPoly_fallFact, evalPoly_fallFact]
  have e1 : (r : Int) + 1 * (t : Int) = ((r + t : Nat) : Int) := by omega
  have e2 : (2 * (r : Int) + 1) + 2 * (t : Int) = ((2 * (r + t) + 1 : Nat) : Int) := by omega
  rw [e1, e2, ← binomNat_mul_fact (r + t) r, ← binomNat_mul_fact (2 * (r + t) + 1) r]
  simp only [evalPoly, Int.mul_zero, Int.add_zero]
  have hlin1 : 2 * (r : Int) + 1 + (t : Int) * 2 = 2 * ((r + t : Nat) : Int) + 1 := by omega
  have hlin2 : 2 * (r : Int) + 2 + (t : Int) * 2 = 2 * ((r + t : Nat) : Int) + 2 := by omega
  rw [hlin1, hlin2]
  generalize (factNat r : Int) = F
  generalize (powNat 2 r : Int) = C2
  generalize (binomNat (r + t) r : Int) = B1
  generalize (binomNat (2 * (r + t) + 1) r : Int) = B2
  generalize ((r + t : Nat) : Int) = J
  rw [Int.mul_sub, Int.mul_add C2]
  have s1 : C2 * (B1 * F * (2 * J + 1)) = F * (C2 * (B1 * (2 * J + 1))) := by ac_rfl
  have s2 : C2 * (B2 * F) = F * (C2 * B2) := by ac_rfl
  have s3 : (2 * J + 2) * (B2 * F) = F * ((2 * J + 2) * B2) := by ac_rfl
  rw [s1, s2, s3, ← Int.mul_add F, ← Int.mul_add C2]
