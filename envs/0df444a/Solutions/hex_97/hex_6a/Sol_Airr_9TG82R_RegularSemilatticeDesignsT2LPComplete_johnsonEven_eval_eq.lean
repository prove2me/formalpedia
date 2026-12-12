-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnsonEven_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:20:31.137508+00:00
-- url     : https://prove2.me/submissions/d7c13022-1083-4d0d-b429-5c54a24ec95d

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_17.hex_e6.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_binomNat_mul_fact
import Theorems.hex_80.hex_e8.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_add
import Theorems.hex_18.hex_ba.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_fallFact
import Theorems.hex_d1.hex_fb.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_mul
import Theorems.hex_5b.hex_a9.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_sub
import Theorems.hex_2d.hex_59.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_trim

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (r t : Nat) (hr : 1 ≤ r) :
    let p := r + t
    let m := 2 * p
    evalPoly (johnsonEvenDiffPoly r) (t : Int) =
      ((factNat r : Int) * (factNat r : Int)) *
        ((((binomNat (p - 1) r : Int) * ((p : Int) * (p : Int)) +
           (binomNat p r : Int) * (((p : Int) + 1) * (3 * (p : Int) - 1)) +
           (binomNat m r : Int) * (p : Int)) * (binomNat (2 * m) r : Int)) -
         ((binomNat m r : Int) * (binomNat m r : Int) * (((p : Int) + 1) * (4 * (p : Int) - 1)))) := by
  dsimp only
  unfold johnsonEvenDiffPoly
  rw [evalPoly_trim, evalPoly_sub, evalPoly_mul, evalPoly_mul, evalPoly_mul,
      evalPoly_add, evalPoly_add, evalPoly_mul, evalPoly_mul, evalPoly_mul,
      evalPoly_mul, evalPoly_mul, evalPoly_mul,
      evalPoly_fallFact, evalPoly_fallFact, evalPoly_fallFact, evalPoly_fallFact]
  have e1 : ((r : Int) - 1) + 1 * (t : Int) = ((r + t - 1 : Nat) : Int) := by omega
  have e2 : (r : Int) + 1 * (t : Int) = ((r + t : Nat) : Int) := by omega
  have e3 : 2 * (r : Int) + 2 * (t : Int) = ((2 * (r + t) : Nat) : Int) := by omega
  have e4 : 4 * (r : Int) + 4 * (t : Int) = ((2 * (2 * (r + t)) : Nat) : Int) := by omega
  rw [e1, e2, e3, e4,
      ← binomNat_mul_fact (r + t - 1) r, ← binomNat_mul_fact (r + t) r,
      ← binomNat_mul_fact (2 * (r + t)) r, ← binomNat_mul_fact (2 * (2 * (r + t))) r]
  simp only [evalPoly, Int.mul_zero, Int.add_zero]
  have h1 : (r : Int) + (t : Int) * 1 = ((r + t : Nat) : Int) := by omega
  have h2 : (r : Int) + 1 + (t : Int) * 1 = ((r + t : Nat) : Int) + 1 := by omega
  have h3 : 3 * (r : Int) - 1 + (t : Int) * 3 = 3 * ((r + t : Nat) : Int) - 1 := by omega
  have h4 : 4 * (r : Int) - 1 + (t : Int) * 4 = 4 * ((r + t : Nat) : Int) - 1 := by omega
  rw [h1, h2, h3, h4]
  generalize (factNat r : Int) = F
  generalize (binomNat (r + t - 1) r : Int) = B1
  generalize (binomNat (r + t) r : Int) = B2
  generalize (binomNat (2 * (r + t)) r : Int) = B3
  generalize (binomNat (2 * (2 * (r + t))) r : Int) = B4
  generalize ((r + t : Nat) : Int) = P
  rw [Int.add_mul _ _ (B4 * F), Int.add_mul _ _ (B4 * F)]
  have s1 : B1 * F * (P * P) * (B4 * F) = F * F * (B1 * (P * P) * B4) := by ac_rfl
  have s2 : B2 * F * ((P + 1) * (3 * P - 1)) * (B4 * F) = F * F * (B2 * ((P + 1) * (3 * P - 1)) * B4) := by ac_rfl
  have s3 : B3 * F * P * (B4 * F) = F * F * (B3 * P * B4) := by ac_rfl
  have s4 : B3 * F * (B3 * F) * ((P + 1) * (4 * P - 1)) = F * F * (B3 * B3 * ((P + 1) * (4 * P - 1))) := by ac_rfl
  rw [s1, s2, s3, s4, ← Int.mul_add (F * F), ← Int.mul_add (F * F), ← Int.mul_sub (F * F),
      ← Int.add_mul _ _ B4, ← Int.add_mul _ _ B4]
