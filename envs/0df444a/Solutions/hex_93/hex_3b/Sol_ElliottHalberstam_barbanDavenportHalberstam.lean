-- Prove2me | solution 1 for ElliottHalberstam.barbanDavenportHalberstam
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:10:07.687036+00:00
-- url     : https://prove2.me/submissions/93a1afd7-8ebd-4c43-b919-a195ea57f6ef

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_88.hex_c0.Thm_ElliottHalberstam_sum_inv_totient_le_sq
import Theorems.hex_76.hex_20.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
import Theorems.hex_eb.hex_fa.Thm_ElliottHalberstam_siegel
import Theorems.hex_41.hex_d2.Thm_ElliottHalberstam_sum_Ioc_div_le
import Theorems.hex_99.hex_cf.Thm_ElliottHalberstam_sum_primSq_le
import Theorems.hex_22.hex_b9.Thm_ElliottHalberstam_sum_vonMangoldt_sq_le
import Theorems.hex_b0.hex_8a.Thm_ElliottHalberstam_exists_sum_inv_totient_div_le
import Theorems.hex_43.hex_a6.Thm_ElliottHalberstam_log_cube_le
import Theorems.hex_6b.hex_3e.Thm_ElliottHalberstam_inv_totient_mul_primSq_le
import Theorems.hex_77.hex_2f.Thm_ElliottHalberstam_varianceBDH_le_primSq

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

end ElliottHalberstam
end

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

theorem primSq_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primSq x d :=
  sum_nonneg fun _ _ ↦ by positivity

/-- `y/2 ≤ max 1 ⌊y⌋` for `y ≥ 0`. -/
theorem half_le_max_one_floor {y : ℝ} : y / 2 ≤ ((max 1 ⌊y⌋₊ : ℕ) : ℝ) := by
  rcases lt_or_ge y 2 with h | h
  · calc y / 2 ≤ 1 := by linarith
      _ ≤ _ := by exact_mod_cast le_max_left 1 ⌊y⌋₊
  · calc y / 2 ≤ y - 1 := by linarith
      _ ≤ ⌊y⌋₊ := (Nat.sub_one_lt_floor y).le
      _ ≤ _ := by exact_mod_cast le_max_right 1 ⌊y⌋₊

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution : BarbanDavenportHalberstamStatement := by
  intro A hA
  set B : ℝ := A + 3 with hB
  obtain ⟨C₀, hC₀, hSW⟩ := siegelWalfiszChar_of_siegel siegel B (by linarith)
  obtain ⟨K, hK⟩ := exists_sum_inv_totient_div_le
  have hK0 : 0 ≤ K := le_trans (by simp) (hK 0)
  refine ⟨24 * C₀ ^ 2 + 2688 + 140 * K + 486 + 1, by positivity, fun x hx Q hQ ↦ ?_⟩
  set L := Real.log x with hLdef
  set N := ⌊x⌋₊ with hN
  set Λ2 := ∑ n ∈ Ioc 0 N, Λ n ^ 2 with hΛ2
  have hx0 : 0 < x := by linarith
  have hL23 : 2 / 3 ≤ L := two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hx.le)
  have hL0 : 0 < L := by linarith
  have hΛ2le : Λ2 ≤ 7 * x * L := sum_vonMangoldt_sq_le (by linarith)
  have hΛ20 : 0 ≤ Λ2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hLB : L ^ B = L ^ A * L ^ 3 := by
    rw [hB, Real.rpow_add hL0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  set Q₁ : ℕ := max 1 ⌊L ^ B⌋₊ with hQ₁
  have hQ₁1 : 1 ≤ Q₁ := le_max_left _ _
  have hQ₁B : L ^ B / 2 ≤ (Q₁ : ℝ) := half_le_max_one_floor
  set α : ℝ := (4 * N + 4) * Λ2 with hα
  set β : ℝ := 5 * Λ2 with hβ
  set M : ℝ := (C₀ * x / L ^ B) ^ 2 with hM
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  -- the bound for each cofactor `k`
  have hk : ∀ k ∈ Icc 1 Q, ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d ≤
      L ^ B * M + 2 * α / Q₁ + 2 * β * ((Q / k : ℕ) : ℝ) := by
    intro k _
    set f : ℕ → ℝ := fun d ↦ ((d.totient : ℝ))⁻¹ * primSq x d with hf
    have hf0 : ∀ d, 0 ≤ f d := fun d ↦ mul_nonneg (by positivity) (primSq_nonneg x d)
    have hsplit : ∑ d ∈ Icc 2 (Q / k), f d ≤ ∑ d ∈ Icc 2 Q₁, f d + ∑ d ∈ Ioc Q₁ (Q / k), f d := by
      rw [← sum_union (disjoint_left.2 fun d h1 h2 ↦ by
        simp only [mem_Icc, mem_Ioc] at h1 h2; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun d _ _ ↦ hf0 d
      simp only [mem_union, mem_Icc, mem_Ioc] at hd ⊢
      omega
    have hsmall : ∑ d ∈ Icc 2 Q₁, f d ≤ L ^ B * M := by
      rcases le_or_gt Q₁ 1 with h1 | h2
      · rw [Icc_eq_empty (by omega), sum_empty]; positivity
      have hQ₁eq : Q₁ = ⌊L ^ B⌋₊ := by
        rw [hQ₁] at h2 ⊢; exact max_eq_right (by omega)
      have hQ₁le : (Q₁ : ℝ) ≤ L ^ B := by rw [hQ₁eq]; exact Nat.floor_le hLBpos.le
      have hle : ∀ d ∈ Icc 2 Q₁, f d ≤ M := by
        intro d hd
        have hd' := mem_Icc.1 hd
        exact inv_totient_mul_primSq_le hSW hx hd'.1
          ((Nat.cast_le.2 hd'.2).trans hQ₁le)
      refine (sum_le_sum hle).trans ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ((Q₁ + 1 - 2 : ℕ) : ℝ) ≤ Q₁ := by exact_mod_cast (by omega : Q₁ + 1 - 2 ≤ Q₁)
        _ ≤ L ^ B := hQ₁le
    have hlarge : ∑ d ∈ Ioc Q₁ (Q / k), f d ≤ 2 * α / Q₁ + 2 * β * ((Q / k : ℕ) : ℝ) := by
      have e : ∀ d ∈ Ioc Q₁ (Q / k), f d = ((d : ℝ) / d.totient * primSq x d) / d := by
        intro d hd
        have hd0 : (0 : ℝ) < d := by
          have := (mem_Ioc.1 hd).1; exact_mod_cast (by omega : 0 < d)
        simp only [hf]; field_simp
      rw [sum_congr rfl e]
      refine sum_Ioc_div_le (fun d ↦ (d : ℝ) / d.totient * primSq x d)
        (fun d ↦ mul_nonneg (by positivity) (primSq_nonneg x d)) hα0 hβ0 (fun r ↦ ?_) hQ₁1 _
      refine (sum_primSq_le x r).trans (le_of_eq ?_)
      simp only [hα, hβ, hN, hΛ2]; ring
    linarith
  -- summing over `k`
  have hS := sum_inv_totient_le_sq hx hQ
  have hsum : ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
        ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d ≤
      8 * L ^ 2 * (L ^ B * M + 2 * α / Q₁) + 2 * β * Q * K := by
    calc _ ≤ ∑ k ∈ Icc 1 Q, (((k.totient : ℝ))⁻¹ * (L ^ B * M + 2 * α / Q₁) +
          2 * β * Q * (((k.totient : ℝ))⁻¹ / k)) := by
          refine sum_le_sum fun k hk' ↦ ?_
          have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk').1
          refine (mul_le_mul_of_nonneg_left (hk k hk') (by positivity)).trans ?_
          have hdiv : ((Q / k : ℕ) : ℝ) ≤ (Q : ℝ) / k := Nat.cast_div_le
          have : ((k.totient : ℝ))⁻¹ * (2 * β * ((Q / k : ℕ) : ℝ)) ≤
              2 * β * Q * (((k.totient : ℝ))⁻¹ / k) := by
            calc ((k.totient : ℝ))⁻¹ * (2 * β * ((Q / k : ℕ) : ℝ))
                ≤ ((k.totient : ℝ))⁻¹ * (2 * β * ((Q : ℝ) / k)) := by gcongr
              _ = _ := by ring
          rw [mul_add]; linarith
      _ = (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * (L ^ B * M + 2 * α / Q₁) +
          2 * β * Q * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ / k := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ ≤ 8 * L ^ 2 * (L ^ B * M + 2 * α / Q₁) + 2 * β * Q * K := by
          gcongr
          exact hK Q
  have hV := varianceBDH_le_primSq hx hQ
  -- the numerics
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have n1 : 8 * L ^ 2 * (L ^ B * M) ≤ 12 * C₀ ^ 2 * (x ^ 2 / L ^ A) := by
    have e : 8 * L ^ 2 * (L ^ B * M) = 8 * C₀ ^ 2 * (x ^ 2 / L ^ A) * (1 / L) := by
      rw [hM, hLB]; field_simp
    rw [e]
    have : 1 / L ≤ 3 / 2 := by rw [div_le_iff₀ hL0]; linarith
    have h0 : 0 ≤ 8 * C₀ ^ 2 * (x ^ 2 / L ^ A) := by positivity
    nlinarith
  have n2 : 8 * L ^ 2 * (2 * α / Q₁) ≤ 1344 * (x ^ 2 / L ^ A) := by
    have hα' : α ≤ 42 * x ^ 2 * L := by
      have : 4 * (N : ℝ) + 4 ≤ 6 * x := by linarith
      calc α ≤ (6 * x) * (7 * x * L) := by
            simp only [hα]; exact mul_le_mul this hΛ2le hΛ20 (by positivity)
        _ = 42 * x ^ 2 * L := by ring
    have hQ₁0 : (0 : ℝ) < Q₁ := by exact_mod_cast hQ₁1
    have hinv : 1 / (Q₁ : ℝ) ≤ 2 / L ^ B := by
      rw [div_le_div_iff₀ hQ₁0 hLBpos]; linarith
    calc 8 * L ^ 2 * (2 * α / Q₁) = 16 * L ^ 2 * α * (1 / Q₁) := by ring
      _ ≤ 16 * L ^ 2 * (42 * x ^ 2 * L) * (2 / L ^ B) := by gcongr
      _ = 1344 * (x ^ 2 / L ^ A) := by rw [hLB]; field_simp; ring
  have n3 : 2 * (2 * β * Q * K) ≤ 140 * K * (x * Q * L) := by
    have : β ≤ 35 * x * L := by simp only [hβ]; linarith
    calc 2 * (2 * β * Q * K) = 4 * β * (Q * K) := by ring
      _ ≤ 4 * (35 * x * L) * (Q * K) := by gcongr
      _ = 140 * K * (x * Q * L) := by ring
  have n4 : 18 * L ^ 4 * Q ≤ 486 * (x * Q * L) := by
    have h3 := log_cube_le hx0.le
    rw [← hLdef] at h3
    calc 18 * L ^ 4 * Q = 18 * (L ^ 3) * (L * Q) := by ring
      _ ≤ 18 * (27 * x) * (L * Q) := by gcongr
      _ = 486 * (x * Q * L) := by ring
  have hxQL : 0 ≤ x * Q * L := by positivity
  have hxA : 0 ≤ x ^ 2 / L ^ A := by positivity
  have hC0 : 0 ≤ C₀ ^ 2 * (x ^ 2 / L ^ A) := by positivity
  nlinarith [mul_nonneg hK0 hxQL]
