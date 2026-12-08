-- Prove2me | solution 1 for FreeProbCore.pauli_symplectic_alternating_and_sym
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:56:58.409968+00:00
-- url     : https://prove2.me/submissions/9fdcc4e6-a855-4dc3-8422-100e600142d7

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem solution {n : Nat} (x z x' z' : Fin n → Bool) :
    sympForm x z x z = 0 ∧ sympForm x z x' z' = sympForm x' z' x z := by
  constructor
  · unfold sympForm
    have heven : ∀ {m : Nat} (f : Fin m → Nat), (∀ i, f i % 2 = 0) → sumFinNat f % 2 = 0 := by
      intro m; induction m with
      | zero => intro f _; rfl
      | succ m ih =>
        intro f hf; unfold sumFinNat
        have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
        have h2 := hf (Fin.last m)
        omega
    apply heven
    intro i
    cases x i <;> cases z i <;> decide
  · unfold sympForm
    congr 1; congr 1; funext i
    rw [Nat.add_comm, Nat.mul_comm (b2n (x i)) (b2n (z' i)), Nat.mul_comm (b2n (z i)) (b2n (x' i))]
