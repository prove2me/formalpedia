-- Prove2me | solution 1 for PvsNP.PCPCircuitReplay.periodic_oracle_distance
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T09:21:19.588282+00:00
-- url     : https://prove2.me/submissions/3a448a75-11f3-4740-9bca-646ad17b2847

import Mathlib

set_option autoImplicit false

theorem solution {Blocks Positions : Type} [Fintype Blocks] [Fintype Positions]
    (target : Positions → Bool) (oracle : Blocks × Positions → Bool) (q : ℕ)
    (each : ∀ b : Blocks,
      Fintype.card Positions ≤ q * Fintype.card {i : Positions // oracle (b,i) ≠ target i}) :
    Fintype.card Blocks * Fintype.card Positions ≤
      q * Fintype.card {p : Blocks × Positions // oracle p ≠ target p.2} := by
  let split : {p : Blocks × Positions // oracle p ≠ target p.2} ≃
      (b : Blocks) × {i : Positions // oracle (b,i) ≠ target i} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2,p.2⟩⟩
      invFun := fun p => ⟨(p.1,p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr split, Fintype.card_sigma, Finset.mul_sum]
  calc
    _ = ∑ _ : Blocks, Fintype.card Positions := by simp
    _ ≤ _ := Finset.sum_le_sum (fun b _ => each b)
