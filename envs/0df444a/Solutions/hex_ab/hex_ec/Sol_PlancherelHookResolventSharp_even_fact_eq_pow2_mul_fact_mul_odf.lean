-- Prove2me | solution 1 for PlancherelHookResolventSharp.even_fact_eq_pow2_mul_fact_mul_odf
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:11:14.881176+00:00
-- url     : https://prove2.me/submissions/f41d9d42-e688-408c-8bfb-b71b13204d32

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (k : Nat) :
    fact (2 * k) = (2 ^ k) * fact k * oddDoubleFact k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    simp only [fact, oddDoubleFact]
    rw [ih]
    -- LHS: (2*m + 2) * ((2*m + 1) * (2^m * fact m * oddDoubleFact m))
    -- RHS: 2^(m+1) * ((m+1) * fact m) * ((2*m + 1) * oddDoubleFact m)
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2m]
    -- Rearrange purely by Nat.mul_assoc / Nat.mul_comm
    calc 2 * (m + 1) * ((2 * m + 1) * (2 ^ m * fact m * oddDoubleFact m))
        = (2 * (m + 1)) * (2 ^ m * fact m * ((2 * m + 1) * oddDoubleFact m)) := by
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 1) (2 ^ m * fact m), Nat.mul_assoc]
      _ = (2 * 2 ^ m) * ((m + 1) * fact m) * ((2 * m + 1) * oddDoubleFact m) := by
            rw [← Nat.mul_assoc]
            congr 1
            calc 2 * (m + 1) * (2 ^ m * fact m)
                = 2 * ((m + 1) * (2 ^ m * fact m)) := Nat.mul_assoc _ _ _
              _ = 2 * (2 ^ m * ((m + 1) * fact m)) := by
                    congr 1
                    rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) (2 ^ m), Nat.mul_assoc]
              _ = (2 * 2 ^ m) * ((m + 1) * fact m) := (Nat.mul_assoc _ _ _).symm
