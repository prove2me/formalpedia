-- Prove2me | solution 1 for HarmonicFrameUncertainty.odd_power_pair_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:42:28.919631+00:00
-- url     : https://prove2.me/submissions/2b718763-c4d7-4543-819e-4fc1ef5c72b4

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (v : Nat) :
    ∀ r : Nat,
      v ^ (2 * r + 1) + 2 * (2 * r + 1) * (v + 1) ^ (2 * r) ≤ (v + 2) ^ (2 * r + 1) ∧
      2 * (v + 1) ^ (2 * r + 1) ≤ (v + 2) ^ (2 * r + 1) + v ^ (2 * r + 1)
  | 0 => by simp; omega
  | r + 1 => by
    obtain ⟨hP, hQ⟩ := solution v r
    let u := v + 1
    let A := (v + 2) ^ (2 * r + 1)
    let B := v ^ (2 * r + 1)
    let C := u ^ (2 * r)
    let S := u * u + 1
    have hA2 : (v + 2) ^ (2 * (r + 1) + 1) = A * S + 2 * u * A := by
      have e1 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      rw [e1, Nat.pow_add]
      have e2 : (v + 2) ^ 2 = S + 2 * u := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, S, u]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [e2, Nat.mul_add, Nat.mul_comm A (2 * u)]
    have hB2 : v ^ (2 * (r + 1) + 1) + 2 * u * B = B * S := by
      have e1 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      rw [e1, Nat.pow_add]
      have e2 : v ^ 2 + 2 * u = S := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, S, u]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      calc
        v ^ (2 * r + 1) * v ^ 2 + 2 * u * B
            = B * v ^ 2 + B * (2 * u) := by rw [Nat.mul_comm (2 * u) B]
        _ = B * (v ^ 2 + 2 * u) := (Nat.mul_add B _ _).symm
        _ = B * S := by rw [e2]
    have hBA : B ≤ A := by omega
    have hQ_next : 2 * u ^ (2 * (r + 1) + 1) ≤
        (v + 2) ^ (2 * (r + 1) + 1) + v ^ (2 * (r + 1) + 1) := by
      have h1 : 2 * u ^ (2 * (r + 1) + 1) ≤ (A + B) * S := by
        have hu : 2 * u ^ (2 * (r + 1) + 1) = (2 * u ^ (2 * r + 1)) * (u * u) := by
          have e : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
          have e2 : u ^ 2 = u * u := by simp [Nat.pow_succ]
          rw [e, Nat.pow_add, e2, Nat.mul_assoc]
        rw [hu]
        exact Nat.mul_le_mul hQ (Nat.le_add_right (u * u) 1)
      have h2 : (A + B) * S + 2 * u * B ≤ (A + B) * S + 2 * u * A :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (2 * u) hBA) _
      have h3 : (v + 2) ^ (2 * (r + 1) + 1) + v ^ (2 * (r + 1) + 1) + 2 * u * B =
          (A + B) * S + 2 * u * A := by
        rw [hA2, Nat.add_mul]
        omega
      omega
    have hP_next : v ^ (2 * (r + 1) + 1) + 2 * (2 * (r + 1) + 1) * u ^ (2 * (r + 1)) ≤
        (v + 2) ^ (2 * (r + 1) + 1) := by
      have h1 : B * S + 2 * (2 * r + 1) * C * (u * u) ≤ A * S := by
        calc
          B * S + 2 * (2 * r + 1) * C * (u * u)
              ≤ B * S + 2 * (2 * r + 1) * C * S :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right (u * u) 1)) _
          _ = (B + 2 * (2 * r + 1) * C) * S := (Nat.add_mul _ _ _).symm
          _ ≤ A * S := Nat.mul_le_mul_right S hP
      have h2 : 4 * (C * (u * u)) ≤ 2 * u * (A + B) := by
        have hq' : 2 * (u * C) ≤ A + B := by
          have eu : u ^ (2 * r + 1) = u * C := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [← eu]; exact hQ
        have hm := Nat.mul_le_mul_left (2 * u) hq'
        have hl : 2 * u * (2 * (u * C)) = 4 * (C * (u * u)) := by
          calc
            2 * u * (2 * (u * C))
                = (2 * 2) * (u * (u * C)) := by
                  rw [Nat.mul_assoc 2 u, ← Nat.mul_assoc u 2, Nat.mul_comm u 2,
                      Nat.mul_assoc 2 u, ← Nat.mul_assoc 2 2]
            _ = 4 * (C * (u * u)) := by
                  rw [← Nat.mul_assoc u u C, Nat.mul_comm (u * u) C]
        rw [hl] at hm
        exact hm
      have hcomb : 2 * (2 * (r + 1) + 1) * u ^ (2 * (r + 1)) =
          2 * (2 * r + 1) * C * (u * u) + 4 * (C * (u * u)) := by
        have eu : u ^ (2 * (r + 1)) = C * (u * u) := by
          have e : 2 * (r + 1) = 2 * r + 2 := by omega
          have e2 : u ^ 2 = u * u := by simp [Nat.pow_succ]
          rw [e, Nat.pow_add, e2]
        rw [eu, Nat.mul_assoc (2 * (2 * r + 1)) C (u * u), ← Nat.add_mul]
        have hc : 2 * (2 * (r + 1) + 1) = 2 * (2 * r + 1) + 4 := by omega
        rw [hc]
      have htot : (v ^ (2 * (r + 1) + 1) + 2 * (2 * (r + 1) + 1) * u ^ (2 * (r + 1))) + 2 * u * B ≤
          (v + 2) ^ (2 * (r + 1) + 1) + 2 * u * B := by
        have hL : (v ^ (2 * (r + 1) + 1) + 2 * (2 * (r + 1) + 1) * u ^ (2 * (r + 1))) + 2 * u * B =
            B * S + 2 * (2 * r + 1) * C * (u * u) + 4 * (C * (u * u)) := by
          rw [hcomb]; omega
        have hR : (v + 2) ^ (2 * (r + 1) + 1) + 2 * u * B = A * S + 2 * u * (A + B) := by
          rw [hA2, Nat.mul_add (2 * u) A B]; omega
        rw [hL, hR]
        omega
      omega
    exact ⟨hP_next, hQ_next⟩
