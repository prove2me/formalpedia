-- Prove2me | solution 1 for RenyiGapFreeGirth.display_66
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:36:48.230174+00:00
-- url     : https://prove2.me/submissions/68bf1e70-0c12-43ce-b622-5a2520c8eb25

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P2M_6a05906f

theorem sum3 (A B C : ℝ) (a b N : ℕ) (hN : a + b + 1 ≤ N) :
    ∑ i ∈ Finset.range N,
      (if i = 0 then A else if i ≤ a then B else if i ≤ a + b then C else 0)
      = A + a * B + b * C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range m,
      (if a + b + 1 + x = 0 then A else if a + b + 1 + x ≤ a then B
        else if a + b + 1 + x ≤ a + b then C else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [h0, add_zero, Finset.sum_range_succ', Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range a,
      (if x + 1 = 0 then A else if x + 1 ≤ a then B
        else if x + 1 ≤ a + b then C else 0) = a * B := by
    rw [Finset.sum_congr rfl (g := fun _ => B)]
    · simp
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [if_neg (by omega), if_pos (by omega)]
  have h2 : ∑ x ∈ Finset.range b,
      (if a + x + 1 = 0 then A else if a + x + 1 ≤ a then B
        else if a + x + 1 ≤ a + b then C else 0) = b * C := by
    rw [Finset.sum_congr rfl (g := fun _ => C)]
    · simp
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [h1, h2]
  simp
  ring

end P2M_6a05906f

theorem solution (k γ : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    renyiVec ((1 : ℝ) : WithTop ℝ) (vProf k γ) =
      2 * Real.log (Kof k γ) - Real.log (Kof k γ) / (Kof k γ)
        - ((γ : ℝ) - 1) / γ * Real.log 2 := by
  show (if (1:ℝ) = 1 then ∑ i, Real.negMulLog (vProf k γ i)
      else (1 - (1:ℝ))⁻¹ * Real.log (∑ i, vProf k γ i ^ (1:ℝ))) = _
  rw [if_pos rfl]
  set K : ℝ := (Kof k γ : ℝ) with hKdef
  have hKcast : K = 2 * γ * k := by rw [hKdef, Kof]; push_cast; ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hγpos : (0 : ℝ) < γ := by exact_mod_cast (by omega : 0 < γ)
  have hKpos : 0 < K := by rw [hKcast]; positivity
  set a : ℕ := 2 * (γ - 1) * γ * k ^ 2 with ha
  set b : ℕ := 4 * γ * k ^ 2 - 2 * γ * k with hb
  have hv : ∀ i : Fin (Kof k γ * Kof k γ), Real.negMulLog (vProf k γ i) =
      (fun n : ℕ => if n = 0 then Real.negMulLog (1 / K) else if n ≤ a then
        Real.negMulLog (2 / K ^ 2) else if n ≤ a + b then Real.negMulLog (1 / K ^ 2)
        else 0) i.val := by
    intro i
    simp only [vProf]
    split_ifs <;> first | rfl | simp
  rw [Finset.sum_congr rfl (fun i _ => hv i)]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n = 0 then Real.negMulLog (1 / K) else if n ≤ a then
        Real.negMulLog (2 / K ^ 2) else if n ≤ a + b then Real.negMulLog (1 / K ^ 2)
        else 0) (Kof k γ * Kof k γ)]
  have hs : 2 * γ * k ≤ 4 * γ * k ^ 2 := by
    have h1 : k ≤ 2 * k ^ 2 := by nlinarith
    calc 2 * γ * k ≤ 2 * γ * (2 * k ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 4 * γ * k ^ 2 := by ring
  have hab : a + b + 1 ≤ Kof k γ * Kof k γ := by
    rw [ha, hb, Kof]
    zify [(by omega : 1 ≤ γ), hs]
    have hk' : (1:ℤ) ≤ k := by exact_mod_cast hk
    have hγ' : (2:ℤ) ≤ γ := by exact_mod_cast hγ
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ γ) (by nlinarith : (0:ℤ) ≤ k^2))
      (by linarith : (0:ℤ) ≤ γ - 1), mul_pos (by linarith : (0:ℤ) < γ) (by linarith : (0:ℤ) < k)]
  rw [P2M_6a05906f.sum3 _ _ _ a b _ hab]
  have hacast : (a : ℝ) = 2 * ((γ : ℝ) - 1) * γ * k ^ 2 := by
    rw [ha]; push_cast [Nat.cast_sub (by omega : 1 ≤ γ)]; ring
  have hbcast : (b : ℝ) = 4 * γ * k ^ 2 - 2 * γ * k := by
    rw [hb]
    push_cast [Nat.cast_sub hs]; ring
  rw [hacast, hbcast]
  simp only [Real.negMulLog]
  have hl1 : Real.log (1 / K) = - Real.log K := by
    rw [one_div, Real.log_inv]
  have hl2 : Real.log (2 / K ^ 2) = Real.log 2 - 2 * Real.log K := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hl3 : Real.log (1 / K ^ 2) = - 2 * Real.log K := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hl1, hl2, hl3]
  rw [hKcast]
  field_simp
  ring
