-- Prove2me | solution 1 for Airr_8Q9A9K.edagger_family_IV_integrality_and_invariants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:23:24.354522+00:00
-- url     : https://prove2.me/submissions/c6c669fb-9c50-41d0-a34d-fb4ec4046178

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_4b.hex_2d.Thm_Airr_8Q9A9K_cube_lin1
import Theorems.hex_87.hex_2c.Thm_Airr_8Q9A9K_int_mul_emod_congr
import Theorems.hex_76.hex_cb.Thm_Airr_8Q9A9K_int_pow_emod
import Theorems.hex_9f.hex_d0.Thm_Airr_8Q9A9K_mul_c_cube
import Theorems.hex_c3.hex_ac.Thm_Airr_8Q9A9K_mul_c_sq
import Theorems.hex_47.hex_72.Thm_Airr_8Q9A9K_sq_lin1
import Theorems.hex_72.hex_7c.Thm_Airr_8Q9A9K_sq_lin2

open Airr_8Q9A9K

theorem solution
    (x0 y z27 : Int) (hy_odd : y % 2 = 1) (hy3 : ¬(3 ∣ y))
    (heq : (4 * x0) ^ 3 + y ^ 4 = 27 * z27) :
    3 ∣ (x0 + 1) ∧ 108 ∣ (12 * x0 - y ^ 2 - 23) ∧
    (∀ a4 a6 : Int, 3 * a4 = x0 + 1 → 108 * a6 = 12 * x0 - y ^ 2 - 23 →
      let b2 := (4 : Int)
      let b4 := 2 * a4
      let b6 := 1 + 4 * a6
      let b8 := 4 * a6 + 1 - a4 ^ 2
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let Δ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = -16 * x0 ∧ c6 = 8 * y ^ 2 ∧ 27 * Δ = -((4 * x0) ^ 3 + y ^ 4)) := by
  have hmod27 : ((4 * x0) ^ 3 + y ^ 4) % 27 = 0 := by omega
  have h1 : 3 ∣ (x0 + 1) := by
    have hmod3 : ((4 * x0) ^ 3 + y ^ 4) % 3 = 0 := by omega
    rw [Int.add_emod, int_pow_emod (4 * x0) 3 3, int_pow_emod y 4 3] at hmod3
    have hy_r : y % 3 = 1 ∨ y % 3 = 2 := by
      have : y % 3 ≠ 0 := fun h => hy3 ⟨y / 3, by omega⟩
      omega
    have hx_r : x0 % 3 = 0 ∨ x0 % 3 = 1 ∨ x0 % 3 = 2 := by omega
    have h4x : (4 * x0) % 3 = x0 % 3 := by omega
    rw [h4x] at hmod3
    rcases hy_r with h_y | h_y <;> rw [h_y] at hmod3 <;>
      (rcases hx_r with h_x | h_x | h_x <;> rw [h_x] at hmod3)
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(x0 + 1) / 3, by omega⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(x0 + 1) / 3, by omega⟩
  have h4div : (12 * x0 - y ^ 2 - 23) % 4 = 0 := by
    have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
    have hy2 : y ^ 2 % 4 = 1 := by
      rw [int_pow_emod y 2 4]
      rcases hy4 with h | h <;> rw [h] <;> decide
    omega
  have h27div : (12 * x0 - y ^ 2 - 23) % 27 = 0 := by
    have hmod27' : (((4 * x0) % 27) ^ 3 + (y % 27) ^ 4) % 27 = 0 := by
      rw [Int.add_emod, int_pow_emod (4 * x0) 3 27, int_pow_emod y 4 27] at hmod27
      rw [Int.add_emod]; exact hmod27
    have h12 : (12 * x0) % 27 = (3 * ((4 * x0) % 27)) % 27 := by
      have : 12 * x0 = 3 * (4 * x0) := by omega
      rw [this]
      exact int_mul_emod_congr (rfl : (3 : Int) % 27 = 3 % 27) (Int.emod_emod (4 * x0) 27).symm
    have hy2 : (y ^ 2) % 27 = ((y % 27) ^ 2) % 27 := int_pow_emod y 2 27
    have hgoal : (12 * x0 - y ^ 2 - 23) % 27 = (3 * ((4 * x0) % 27) + 729 - (y % 27) ^ 2 - 23) % 27 := by
      omega
    rw [hgoal]
    have hx_lo : 0 ≤ (4 * x0) % 27 := Int.emod_nonneg _ (by decide)
    have hx_hi : (4 * x0) % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
    have hy_lo : 0 ≤ y % 27 := Int.emod_nonneg _ (by decide)
    have hy_hi : y % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
    have hy_nz : (y % 27) % 3 ≠ 0 := fun hz => hy3 ⟨y / 3, by omega⟩
    let fx : Fin 27 := ⟨((4 * x0) % 27).toNat, by omega⟩
    let fy : Fin 27 := ⟨(y % 27).toNat, by omega⟩
    have hfx : (fx.val : Int) = (4 * x0) % 27 := Int.toNat_of_nonneg hx_lo
    have hfy : (fy.val : Int) = y % 27 := Int.toNat_of_nonneg hy_lo
    have hcheck : ∀ a b : Fin 27, b.val % 3 ≠ 0 → (a.val ^ 3 + b.val ^ 4) % 27 = 0 →
        (3 * a.val + 729 - (b.val ^ 2 + 23)) % 27 = 0 := by decide
    have hcond : (fx.val ^ 3 + fy.val ^ 4) % 27 = 0 := by
      have hcast : ((fx.val ^ 3 + fy.val ^ 4 : Nat) : Int) = ((4 * x0) % 27) ^ 3 + (y % 27) ^ 4 := by
        rw [← hfx, ← hfy]; simp only [Int.natCast_add, Int.natCast_pow]
      omega
    have hres := hcheck fx fy (by omega) hcond
    have hle : fy.val ^ 2 + 23 ≤ 3 * fx.val + 729 := by
      have hfy_lt : fy.val < 27 := fy.isLt
      have : fy.val * fy.val ≤ 26 * 26 := Nat.mul_le_mul (by omega) (by omega)
      have hpow : fy.val ^ 2 = fy.val * fy.val := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    have hcast2 : ((3 * fx.val + 729 - (fy.val ^ 2 + 23) : Nat) : Int) =
                  3 * ((4 * x0) % 27) + 729 - (y % 27) ^ 2 - 23 := by
      rw [Int.ofNat_sub hle]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, hfx, hfy]
      omega
    omega
  refine ⟨h1, ⟨(12 * x0 - y ^ 2 - 23) / 108, by omega⟩, ?_⟩
  intro a4 a6 ha4 ha6
  refine ⟨by omega, by omega, ?_⟩
  have h1728 :
      1728 * (-(4 : Int) ^ 2 * (4 * a6 + 1 - a4 ^ 2) - 8 * (2 * a4) ^ 3 -
              27 * (1 + 4 * a6) ^ 2 + 9 * 4 * (2 * a4) * (1 + 4 * a6)) =
      (16 + (-48) * a4) ^ 3 - (-280 + 288 * a4 + (-864) * a6) ^ 2 := by
    have hc4_exp := cube_lin1 16 (-48) a4
    have hc6_exp := sq_lin2 (-280) 288 (-864) a4 a6
    have h2u3 := mul_c_cube 2 a4
    have h14v := sq_lin1 1 4 a6
    have hu2 : a4 ^ 2 = a4 * a4 := by rw [Int.pow_succ, Int.pow_one]
    have huv : 9 * 4 * (2 * a4) * (1 + 4 * a6) = 72 * a4 + 288 * (a4 * a6) := by
      rw [Int.mul_add]; simp only [Int.mul_assoc]
      have : 9 * (4 * (2 * (a4 * (4 * a6)))) = 288 * (a4 * a6) := by
        rw [← Int.mul_assoc a4 4 a6, Int.mul_comm a4 4, Int.mul_assoc 4 a4 a6]
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
      rw [this]; omega
    rw [hc4_exp, hc6_exp, h2u3, h14v, hu2, huv]
    omega
  have hc4_eq : 16 + (-48) * a4 = (-16) * x0 := by omega
  have hc6_eq : -280 + 288 * a4 + (-864) * a6 = 8 * y ^ 2 := by omega
  rw [hc4_eq, hc6_eq] at h1728
  have hpow3 : ((-16) * x0) ^ 3 = -64 * (4 * x0) ^ 3 := by
    rw [mul_c_cube (-16) x0, mul_c_cube 4 x0]; omega
  have hpow2 : (8 * y ^ 2) ^ 2 = 64 * y ^ 4 := by
    rw [Int.pow_succ, Int.pow_one, mul_c_sq 8 (y ^ 2)]
    have hy4 : y ^ 2 * y ^ 2 = y ^ 4 := (Int.pow_add y 2 2).symm
    rw [hy4]; omega
  rw [hpow3, hpow2] at h1728
  omega
