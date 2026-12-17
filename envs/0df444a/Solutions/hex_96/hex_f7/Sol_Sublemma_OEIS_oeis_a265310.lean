-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a265310
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:15.234555+00:00
-- url     : https://prove2.me/submissions/b54abda0-2231-4597-9c2f-b297352fafd2

import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Definitions.hex_cc.hex_ed.Def_Sublemma_Rem_oeis_a265310

set_option autoImplicit false

open Problem

open Finset Problem Nat
def O (n : ℕ) := Ico 1 n \ n.properDivisors
theorem mo {x n : ℕ} : x ∈ O n ↔ 0 < x ∧ x < n ∧ ¬x ∣ n := by
  simp only [O,mem_sdiff,mem_Ico,mem_properDivisors];omega
theorem L {n : ℕ} (hn : 1 < n) :
    IsLeast {k | 0 < k ∧ divisorProduct n ∣ k !} n ↔ ¬n ∣ (O n).prod id := by
  obtain ⟨m,rfl⟩ : ∃ m,n = m + 1 := ⟨n - 1,by omega⟩
  have e : (O (m + 1)).prod id * (m + 1).properDivisors.prod id = m ! := by
    rw [← prod_Ico_id_eq_factorial];exact prod_sdiff (filter_subset _ _)
  have P : 0 < (m + 1).properDivisors.prod id := prod_pos fun _ h => pos_of_mem_properDivisors h
  have D : divisorProduct (m + 1) = (m + 1) * (m + 1).properDivisors.prod id := by
    rw [divisorProduct,← insert_self_properDivisors (by omega),prod_insert self_notMem_properDivisors];rfl
  refine ⟨fun h d => ?_,fun h => ⟨⟨by omega,?_⟩,fun k hk => ?_⟩⟩
  · have := h.2 ⟨by omega,D ▸ e ▸ mul_dvd_mul_right d _⟩;omega
  · rw [D,factorial_succ,← e];exact mul_dvd_mul_left _ (dvd_mul_left _ _)
  · by_contra! hlt
    exact h ((Nat.mul_dvd_mul_iff_right P).1 (e ▸ D ▸ hk.2.trans (factorial_dvd_factorial (by omega))))
theorem P {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≤ 2 * p) : ¬n ∣ (O n).prod id := fun h => by
  obtain ⟨x,hx,j,rfl⟩ := (hp.prime.dvd_finsetProd_iff id).mp (hpn.trans h)
  have := mo.1 hx
  have : j < 2 := Nat.lt_of_mul_lt_mul_left (by omega : p * j < p * 2)
  interval_cases j <;> simp_all
theorem U {n c : ℕ} (hc : 0 < c) (h : 2 * c < n) : n - c ∈ O n :=
  mo.2 ⟨by omega,by omega,fun d => by
    have := Nat.le_of_dvd hc (by simpa [show n - (n - c) = c by omega] using Nat.dvd_sub d dvd_rfl);omega⟩
theorem K {a b : ℕ} (h : 16 < a * b) (ha : 3 ≤ a) (hb : 3 ≤ b) : a * b ∣ (O (a * b)).prod id := by
  have W (u v) (hu : a ∣ u) (hv : b ∣ v) (_ : 0 < u) (_ : 0 < v) (_ : 2 * u < a * b) (_ : 2 * v < a * b)
      (_ : u ≠ v) : a * b ∣ (O (a * b)).prod id :=
    (mul_dvd_mul (Nat.dvd_sub (dvd_mul_right a b) hu) (Nat.dvd_sub (dvd_mul_left b a) hv)).trans
      (by simpa [show a * b - u ≠ a * b - v by omega] using
        prod_dvd_prod_of_subset {a * b - u,a * b - v} _ id (by simp [insert_subset_iff,U, *]))
  rcases eq_or_ne a b with rfl | hne
  · exact W a (2 * a) dvd_rfl (dvd_mul_left a 2) (by omega) (by omega) (by nlinarith) (by nlinarith) (by omega)
  · exact W a b dvd_rfl dvd_rfl (by omega) (by omega) (by nlinarith) (by nlinarith) hne
theorem F {c : ℕ} (h : 1 < c) (hp : ¬c.Prime) : ∃ a b,2 ≤ a ∧ a ≤ b ∧ c = a * b :=
  ⟨_,_, (minFac_prime (by omega)).two_le,minFac_le_div (by omega) hp, (Nat.mul_div_cancel' (minFac_dvd c)).symm⟩
theorem solution : ∀ n : ℕ, 0 < n →
    (IsLeast {k : ℕ | 0 < k ∧ divisorProduct n ∣ k.factorial} n ↔
      n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n = 2 * p) ∨ n = 1 ∨ n = 8 ∨ n = 9) := by
  intro n hn
  rcases eq_or_ne n 1 with rfl | h1
  · exact iff_of_true ⟨⟨by decide,by decide⟩,fun _ h => h.1⟩ (by simp)
  rw [L (by omega)]
  refine ⟨fun h => or_iff_not_imp_left.2 fun hp => or_iff_not_imp_left.2 fun ht => Or.inr ?_,?_⟩
  · by_cases hl : 16 < n
    · refine (h ?_).elim
      obtain ⟨a,b,ha,hab,rfl⟩ := F (by omega) hp
      by_cases h3 : 3 ≤ a
      · exact K hl h3 (by omega)
      · obtain rfl : a = 2 := by omega
        obtain ⟨c,d,hc,hcd,rfl⟩ := F (by omega) fun hb => ht ⟨_,hb,rfl⟩
        have := K (a := 2 * c) (b := d) (by nlinarith) (by omega) (by nlinarith)
        rwa [mul_assoc] at this
    · exact ((by decide : ∀ t : Fin 17,1 < t.1 → ¬t.1.Prime → ¬t.1 ∣ (O t).prod id →
        t.1 = 8 ∨ t.1 = 9 ∨ t.1 = 2 * (t.1 / 2) ∧ (t.1 / 2).Prime) ⟨n,by omega⟩ (show 1 < n by omega) hp h).imp_right
          fun h => h.resolve_right fun h => ht ⟨_,h.2,h.1⟩
  · rintro (hp | ⟨p,hp,rfl⟩ | rfl | rfl | rfl)
    exacts [P hp dvd_rfl (by omega),P hp (dvd_mul_left p 2) le_rfl, (h1 rfl).elim,by decide,by decide]
