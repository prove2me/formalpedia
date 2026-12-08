-- Prove2me | solution 1 for SeidelMatrixCore.cycle_even_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:14:08.610949+00:00
-- url     : https://prove2.me/submissions/9f7b443d-86fd-40ed-8785-17f15cb00c17

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (h g y f : Nat) (hg3 : g ∣ 3) (hgf : g ∣ f) (hh : h ∣ f / g) :
    g * y ∣ (3 * f * y) / (g * h) := by
  rcases hg3 with ⟨a, ha⟩
  rcases hgf with ⟨q, hq⟩
  have hpos_g : 0 < g := by
    rcases g with _ | g'
    · simp at ha
    · exact Nat.succ_pos g'
  have hqeq : f / g = q := by
    rw [hq, Nat.mul_div_cancel_left q hpos_g]
  rw [hqeq] at hh
  rcases hh with ⟨r, hr⟩
  have hfg : f = g * h * r := by
    rw [hq, hr, Nat.mul_assoc]
  by_cases hh0 : h = 0
  · subst hh0
    simp [hfg]
  · have hpos_gh : 0 < g * h := Nat.mul_pos hpos_g (Nat.pos_of_ne_zero hh0)
    have hnum : 3 * f * y = (g * h) * (a * r * (g * y)) := by
      rw [ha, hfg]
      calc
        (g * a) * (g * h * r) * y
            = (g * h) * (g * a * r * y) := by
                rw [Nat.mul_comm (g * a) (g * h * r)]
                have t1 : (g * h * r) * (g * a) = (g * h) * (r * (g * a)) := Nat.mul_assoc (g * h) r (g * a)
                rw [t1, Nat.mul_assoc]
                congr 1
                rw [Nat.mul_comm r (g * a), Nat.mul_assoc]
        _ = (g * h) * (a * r * (g * y)) := by
                congr 1
                rw [Nat.mul_comm g a, Nat.mul_assoc a g r, Nat.mul_comm g r, ← Nat.mul_assoc a r g,
                    Nat.mul_assoc (a * r) g y]
    rw [hnum, Nat.mul_div_cancel_left _ hpos_gh]
    exact Nat.dvd_mul_left (g * y) (a * r)
