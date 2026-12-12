-- Prove2me | solution 1 for AbelianRamsey.christoffel_avoids_abPower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:25:03.552467+00:00
-- url     : https://prove2.me/submissions/2d2bbaea-fe21-4b4c-bcb6-f3edd8bc7e22

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_b0.hex_a4.Thm_AbelianRamsey_christoffelS_isBinary
import Theorems.hex_d7.hex_0b.Thm_AbelianRamsey_sum_blocks_eq_span

open AbelianRamsey

theorem solution (r p c : Nat) (hr : 2 ≤ r) (_hp1 : 1 ≤ p) (hpr : p < r)
    (hgcd : Nat.gcd p r = 1) :
    ¬ HasAbPower (christoffelS r p c) (r * r - 1) r := by
  rintro ⟨m, i, d, hm, hlen, hblks⟩
  have hr1 : 1 ≤ r := by omega
  have hrr : 1 ≤ r * r := Nat.mul_le_mul hr1 hr1
  have hm_lt : m < r := by
    by_cases hge : r ≤ m
    · exfalso
      have : r * r ≤ r * m := Nat.mul_le_mul_left r hge
      omega
    · omega
  have hS := christoffelS_isBinary r p c (by omega) (by omega)
  have hsum1 : (List.range r).foldl
      (fun acc j => acc + blockWt (christoffelS r p c) (i + j * m) m) 0 = r * d := by
    have hcongr : ∀ k, (∀ j, j < k → blockWt (christoffelS r p c) (i + j * m) m = d) →
        (List.range k).foldl (fun acc j => acc + blockWt (christoffelS r p c) (i + j * m) m) 0 = k * d := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [ih (fun j hj => hk j (by omega)), hk k (Nat.lt_succ_self k), Nat.add_mul, Nat.one_mul]
    exact hcongr r hblks
  rw [sum_blocks_eq_span hS i m r] at hsum1
  have hspan_mp : christoffelS r p c (i + r * m) - christoffelS r p c i = m * p := by
    unfold christoffelS
    have h0 : c / r ≤ (i * p + c) / r := Nat.div_le_div_right (Nat.le_add_left _ _)
    have h1 : (i * p + c) / r ≤ ((i + r * m) * p + c) / r :=
      Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
    have hrew : (i + r * m) * p + c = (i * p + c) + (m * p) * r := by
      have : (r * m) * p = (m * p) * r := by
        rw [Nat.mul_assoc, Nat.mul_comm r (m * p)]
      rw [Nat.add_mul, this]; omega
    rw [hrew, Nat.add_mul_div_right _ _ (by omega)]
    omega
  have heq : m * p = r * d := by omega
  have hdvd_mp : r ∣ p * m := ⟨d, by rw [Nat.mul_comm p m]; exact heq⟩
  have hcop : Nat.Coprime r p := by
    unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd
  have hdvd_m : r ∣ m := hcop.dvd_of_dvd_mul_left hdvd_mp
  have hle : r ≤ m := Nat.le_of_dvd (by omega) hdvd_m
  omega
