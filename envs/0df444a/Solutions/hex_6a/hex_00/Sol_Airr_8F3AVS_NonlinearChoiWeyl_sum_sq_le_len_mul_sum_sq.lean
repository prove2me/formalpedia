-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.sum_sq_le_len_mul_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:39:13.69939+00:00
-- url     : https://prove2.me/submissions/4512917e-e173-42f2-b58b-9f387ecd86c1

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_9f.hex_18.Thm_Airr_8F3AVS_NonlinearChoiWeyl_int_sq_nonneg

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (l : List Int) :
    (l.foldl (· + ·) 0) * (l.foldl (· + ·) 0) ≤
      (l.length : Int) * l.foldl (fun acc x => acc + x * x) 0 := by
  have haux : ∀ (xs : List Int) (s q : Int) (k : Nat),
      q ≥ 0 → s * s ≤ (k : Int) * q →
      (xs.foldl (· + ·) s) * (xs.foldl (· + ·) s) ≤
        ((k + xs.length : Nat) : Int) * xs.foldl (fun acc x => acc + x * x) q := by
    intro xs
    induction xs with
    | nil =>
      intro s q k _ h
      simpa using h
    | cons x rest ih =>
      intro s q k hq h
      simp only [List.foldl_cons, List.length_cons]
      have hq' : q + x * x ≥ 0 := by
        have hx := int_sq_nonneg x
        omega
      have hstep : (s + x) * (s + x) ≤ ((k + 1 : Nat) : Int) * (q + x * x) := by
        cases k with
        | zero =>
          have hs0 : s * s ≤ 0 := by simpa using h
          have hspos := int_sq_nonneg s
          have hss : s * s = 0 := by omega
          have hs : s = 0 := by
            rcases Int.mul_eq_zero.mp hss with h1 | h1 <;> exact h1
          subst hs
          simp only [Int.zero_add, Nat.zero_add, Int.ofNat_one, Int.one_mul]
          omega
        | succ m =>
          have hkpos : ((m + 1 : Nat) : Int) > 0 := by omega
          have hdiff : ((m + 1 : Nat) : Int) *
              (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) =
              ((m + 2 : Nat) : Int) * (((m + 1 : Nat) : Int) * q - s * s) +
              (s - ((m + 1 : Nat) : Int) * x) * (s - ((m + 1 : Nat) : Int) * x) := by
            grind
          have hsq := int_sq_nonneg (s - ((m + 1 : Nat) : Int) * x)
          have hterm1 : ((m + 2 : Nat) : Int) * (((m + 1 : Nat) : Int) * q - s * s) ≥ 0 := by
            apply Int.mul_nonneg
            · omega
            · omega
          have hprod : ((m + 1 : Nat) : Int) *
              (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) ≥ 0 := by
            omega
          have hge : ((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x) ≥ 0 := by
            rcases Int.le_total 0 (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) with hpos | hneg
            · exact hpos
            · rcases Int.lt_or_eq_of_le hneg with hlt | heq
              · exfalso
                have hmul_neg : ((m + 1 : Nat) : Int) *
                    (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) < 0 :=
                  Int.mul_neg_of_pos_of_neg hkpos hlt
                omega
              · rw [heq]; exact Int.le_refl 0
          have hcast : ((m + 1 + 1 : Nat) : Int) = ((m + 2 : Nat) : Int) := rfl
          rw [hcast]
          omega
      have hrec := ih (s + x) (q + x * x) (k + 1) hq' hstep
      have hlen : (k + 1 + rest.length : Nat) = k + (rest.length + 1) := by omega
      rw [hlen] at hrec
      exact hrec
  have h0 := haux l 0 0 0 (by omega) (by omega)
  simpa using h0
