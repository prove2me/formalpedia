-- Prove2me | solution 1 for HypergraphBlowupCore.iterative_density_propagation_any_r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:16:45.865566+00:00
-- url     : https://prove2.me/submissions/0ba82a6b-b4f6-4972-8901-8de7bdf14c37

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem solution (A B : Nat) (seq : Nat → Nat)
    (hstep : ∀ r, A * seq r ≤ seq (r + 1) * B) :
    ∀ r : Nat, A ^ r * seq 0 ≤ seq r * B ^ r
  | 0 => by simp
  | r + 1 => by
    have ih := solution A B seq hstep r
    have hs := hstep r
    -- A^(r+1) * seq 0 = A * (A^r * seq 0) <= A * (seq r * B^r) = (A * seq r) * B^r
    -- <= (seq (r+1) * B) * B^r = seq (r+1) * B^(r+1)
    have h1 : A ^ (r + 1) * seq 0 = A * (A ^ r * seq 0) := by
      rw [Nat.pow_succ, Nat.mul_comm (A ^ r) A, Nat.mul_assoc]
    have h2 : A * (A ^ r * seq 0) ≤ A * (seq r * B ^ r) := Nat.mul_le_mul_left A ih
    have h3 : A * (seq r * B ^ r) = (A * seq r) * B ^ r := (Nat.mul_assoc A (seq r) (B ^ r)).symm
    have h4 : (A * seq r) * B ^ r ≤ (seq (r + 1) * B) * B ^ r := Nat.mul_le_mul_right (B ^ r) hs
    have h5 : (seq (r + 1) * B) * B ^ r = seq (r + 1) * B ^ (r + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (B ^ r) B, Nat.mul_assoc]
    omega
