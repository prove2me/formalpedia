-- Prove2me | solution 1 for CernyMarkovCore.ratchet_noncritical_poisson_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:40:21.842149+00:00
-- url     : https://prove2.me/submissions/55963492-52ed-4b98-81d9-d159b6458ff5

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (p q n k Rn Rprev Rcurr Rnext R1 : Int)
    (h1 : p * Rcurr = q * Rprev)
    (h2 : p * Rnext = q * Rcurr)
    (hb : p * R1 = q) :
    let Q := p + q
    let D := p - q
    let U := fun j Rj => D * Q * j - q * Q * (Rj - Rn)
    U 0 Rn = 0 ∧
    Q * U k Rcurr = D * D * Q + p * U (k - 1) Rnext + q * U (k + 1) Rprev ∧
    Q * U (n - 1) 1 = D * D * Q + p * U (n - 2) R1 + q * U (n - 1) 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_zero, Int.sub_self]
  · have hgeom : (p + q) * Rcurr - p * Rnext - q * Rprev = 0 := by
      rw [Int.add_mul]; omega
    have hlin : (p + q) * ((p - q) * (p + q) * k)
        - p * ((p - q) * (p + q) * (k - 1))
        - q * ((p - q) * (p + q) * (k + 1))
        = (p - q) * (p - q) * (p + q) := by
      have s1 : ∀ A : Int, (p + q) * (A * k) - p * (A * (k - 1)) - q * (A * (k + 1))
          = (p - q) * A := by
        intro A
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
        have e1 : p * (A * k) = A * p * k := by rw [← Int.mul_assoc, Int.mul_comm p A]
        have e2 : q * (A * k) = A * q * k := by rw [← Int.mul_assoc, Int.mul_comm q A]
        have e3 : p * (A * 1) = p * A := by rw [Int.mul_one]
        have e4 : q * (A * 1) = q * A := by rw [Int.mul_one]
        rw [e1, e2, e3, e4]
        omega
      rw [s1 ((p - q) * (p + q)), ← Int.mul_assoc]
    have hrn : (p + q) * (q * (p + q) * Rn) - p * (q * (p + q) * Rn) - q * (q * (p + q) * Rn) = 0 := by
      rw [Int.add_mul]; omega
    have hrr : (p + q) * (q * (p + q) * Rcurr) - p * (q * (p + q) * Rnext) - q * (q * (p + q) * Rprev) = 0 := by
      generalize q * (p + q) = B
      calc (p + q) * (B * Rcurr) - p * (B * Rnext) - q * (B * Rprev)
          = B * ((p + q) * Rcurr - p * Rnext - q * Rprev) := by
            simp only [Int.mul_sub]
            have a1 : (p + q) * (B * Rcurr) = B * ((p + q) * Rcurr) := by
              rw [← Int.mul_assoc, Int.mul_comm (p + q) B, Int.mul_assoc]
            have a2 : p * (B * Rnext) = B * (p * Rnext) := by
              rw [← Int.mul_assoc, Int.mul_comm p B, Int.mul_assoc]
            have a3 : q * (B * Rprev) = B * (q * Rprev) := by
              rw [← Int.mul_assoc, Int.mul_comm q B, Int.mul_assoc]
            rw [a1, a2, a3]
        _ = B * 0 := by rw [hgeom]
        _ = 0 := Int.mul_zero B
    have exp1 : (p + q) * ((p - q) * (p + q) * k - q * (p + q) * (Rcurr - Rn))
        = (p + q) * ((p - q) * (p + q) * k) - (p + q) * (q * (p + q) * Rcurr) + (p + q) * (q * (p + q) * Rn) := by
      simp only [Int.mul_sub]; omega
    have exp2 : p * ((p - q) * (p + q) * (k - 1) - q * (p + q) * (Rnext - Rn))
        = p * ((p - q) * (p + q) * (k - 1)) - p * (q * (p + q) * Rnext) + p * (q * (p + q) * Rn) := by
      simp only [Int.mul_sub]; omega
    have exp3 : q * ((p - q) * (p + q) * (k + 1) - q * (p + q) * (Rprev - Rn))
        = q * ((p - q) * (p + q) * (k + 1)) - q * (q * (p + q) * Rprev) + q * (q * (p + q) * Rn) := by
      simp only [Int.mul_sub]; omega
    rw [exp1, exp2, exp3]
    omega
  · -- Reflecting barrier: (p+q)*U(n-1, 1) - q*U(n-1, 1) - p*U(n-2, R1) = p*(U(n-1, 1) - U(n-2, R1))
    -- = p*(D*Q - q*Q*(1 - R1)) = p*D*Q - q*Q*(p - p*R1) = p*D*Q - q*Q*(p - q) = D^2*Q!
    have hsplit : (p + q) * ((p - q) * (p + q) * (n - 1) - q * (p + q) * (1 - Rn))
        - q * ((p - q) * (p + q) * (n - 1) - q * (p + q) * (1 - Rn))
        = p * ((p - q) * (p + q) * (n - 1) - q * (p + q) * (1 - Rn)) := by
      rw [Int.add_mul]; omega
    have hdiff : ((p - q) * (p + q) * (n - 1) - q * (p + q) * (1 - Rn))
        - ((p - q) * (p + q) * (n - 2) - q * (p + q) * (R1 - Rn))
        = (p - q) * (p + q) - q * (p + q) * (1 - R1) := by
      have hn : (n - 1) - (n - 2) = 1 := by omega
      have h1' : (p - q) * (p + q) * (n - 1) - (p - q) * (p + q) * (n - 2) = (p - q) * (p + q) := by
        rw [← Int.mul_sub, hn, Int.mul_one]
      have h2' : q * (p + q) * (1 - Rn) - q * (p + q) * (R1 - Rn) = q * (p + q) * (1 - R1) := by
        rw [← Int.mul_sub]
        have hr : (1 - Rn) - (R1 - Rn) = 1 - R1 := by omega
        rw [hr]
      omega
    have hmul : p * ((p - q) * (p + q) - q * (p + q) * (1 - R1))
        = (p - q) * (p - q) * (p + q) := by
      rw [Int.mul_sub]
      have ha : p * (q * (p + q) * (1 - R1)) = q * (p + q) * (p - q) := by
        calc p * (q * (p + q) * (1 - R1))
            = (q * (p + q)) * (p * (1 - R1)) := by
              rw [← Int.mul_assoc, Int.mul_comm p (q * (p + q)), Int.mul_assoc]
          _ = (q * (p + q)) * (p - p * R1) := by rw [Int.mul_sub, Int.mul_one]
          _ = (q * (p + q)) * (p - q) := by rw [hb]
      rw [ha]
      have hb1 : p * ((p - q) * (p + q)) = p * (p - q) * (p + q) := by rw [← Int.mul_assoc]
      have hb2 : q * (p + q) * (p - q) = q * (p - q) * (p + q) := by
        rw [Int.mul_assoc, Int.mul_comm (p + q) (p - q), ← Int.mul_assoc]
      rw [hb1, hb2, ← Int.sub_mul, ← Int.sub_mul]
    have hcomb : p * ((p - q) * (p + q) * (n - 1) - q * (p + q) * (1 - Rn))
        - p * ((p - q) * (p + q) * (n - 2) - q * (p + q) * (R1 - Rn))
        = (p - q) * (p - q) * (p + q) := by
      rw [← Int.mul_sub, hdiff, hmul]
    omega
