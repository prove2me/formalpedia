-- Prove2me | solution 2 for HeisenbergSU3Chasms.cb_pencil_bell_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:08:50.547778+00:00
-- url     : https://prove2.me/submissions/54384452-4476-4f1e-a478-b3708ca98662

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_ff.hex_19.Thm_HeisenbergSU3Chasms_sumN_zero_of

open HeisenbergSU3Chasms

theorem solution (d : Nat) (phi : Nat → Nat → Rat) (a j : Nat) (hj : j < d) :
    let kronecker : Nat → Nat → Rat := fun i k => if i = k then 1 else 0
    sumN d (fun k => kronecker j k * phi a k) = phi a j := by
  intro kronecker
  have hgen : ∀ n, j < n → sumN n (fun k => kronecker j k * phi a k) = phi a j := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero j)
    | succ m ih =>
      intro hlt
      simp only [sumN]
      by_cases heq : j = m
      · subst heq
        have hzero : sumN j (fun k => kronecker j k * phi a k) = 0 :=
          sumN_zero_of j _ (fun k hk => by
            dsimp only [kronecker]
            have hne : j ≠ k := Nat.ne_of_gt hk
            simp [hne])
        rw [hzero]
        dsimp only [kronecker]; simp; grind
      · have hlt' : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) heq
        rw [ih hlt']
        dsimp only [kronecker]; simp [heq]; grind
  exact hgen d hj
