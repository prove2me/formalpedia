-- Prove2me | solution 1 for ThreePrimes.ram_eq_sum_divisors
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:06.985469+00:00
-- url     : https://prove2.me/submissions/f05d359e-dece-408c-89c2-6cacc561cb15

import Mathlib
import Definitions.hex_ae.hex_0b.Def_TP_ThreePrimes_Ramanujan
import Theorems.hex_36.hex_72.Thm_ThreePrimes_sum_e_int_mul_div

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

/-- `∑_{d ∣ n} μ(d) = [n = 1]`. -/
theorem sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, ((μ d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ ↦ f n)
    (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply] at h
  exact h

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ram q n = ∑ d ∈ q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ n), (d : ℂ) * ((μ (q / d) : ℤ) : ℂ) := by
  -- the coprimality indicator
  have hind : ∀ b, (if Nat.Coprime b q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors.filter (fun d ↦ d ∣ b), ((μ d : ℤ) : ℂ) := by
    intro b
    have hdiv : (Nat.gcd b q).divisors = q.divisors.filter (fun d ↦ d ∣ b) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩
        exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right b hq).ne'⟩
    rw [← hdiv, sum_divisors_moebius]
  -- expand
  have h1 : ram q n = ∑ b ∈ range q, ∑ d ∈ q.divisors.filter (fun d ↦ d ∣ b),
      ((μ d : ℤ) : ℂ) * e (n * b / q) := by
    rw [ram, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← sum_mul, ← hind]
    split_ifs <;> simp
  -- swap the sums
  have h2 : ∑ b ∈ range q, ∑ d ∈ q.divisors.filter (fun d ↦ d ∣ b),
      ((μ d : ℤ) : ℂ) * e (n * b / q) =
        ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * ∑ b ∈ (range q).filter (fun b ↦ d ∣ b),
          e (n * b / q) := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  -- the inner sum over multiples of `d`
  have h3 : ∀ d ∈ q.divisors, ∑ b ∈ (range q).filter (fun b ↦ d ∣ b), e (n * b / q) =
      if ((q / d : ℕ) : ℤ) ∣ n then ((q / d : ℕ) : ℂ) else 0 := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    set k := q / d with hk
    have hqk : q = d * k := (Nat.mul_div_cancel' hdq).symm
    have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have himg : (range q).filter (fun b ↦ d ∣ b) = (range k).image (fun c ↦ d * c) := by
      ext b
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hb, c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        rw [hqk] at hb
        exact lt_of_mul_lt_mul_left hb (Nat.zero_le _)
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [hqk]
        exact Nat.mul_lt_mul_of_pos_left hc hd0
    rw [himg, sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hd0 h)]
    have := sum_e_int_mul_div hk0 n
    rw [← this]
    refine sum_congr rfl fun c _ ↦ ?_
    congr 1
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [hqk]
    push_cast
    field_simp
  rw [h1, h2, sum_congr rfl (fun d hd ↦ by rw [h3 d hd])]
  -- reindex `d ↦ q / d`
  rw [← Nat.sum_div_divisors q (fun d ↦ ((μ d : ℤ) : ℂ) * if ((q / d : ℕ) : ℤ) ∣ n then
    ((q / d : ℕ) : ℂ) else 0)]
  rw [sum_filter]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  rw [Nat.div_div_self hdq hq.ne']
  split_ifs <;> ring
