-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.fn_tb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:33.342253+00:00
-- url     : https://prove2.me/submissions/9885f8e0-d995-42a4-8370-927aa21019db

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.PR

namespace RS3_PR9a

theorem q_bounds (N : ℕ) (f : ℕ → ℕ) (hN : 1 ≤ N) :
    0 ≤ collisionProb N f ∧ collisionProb N f ≤ 1 := by
  unfold collisionProb
  have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hN']
  have h1 := Finset.card_filter_le (Finset.range N ×ˢ Finset.range N)
    (fun x : ℕ × ℕ => f x.1 = f x.2)
  have h2 : ((Finset.range N ×ˢ Finset.range N).card : ℝ) = (N : ℝ) ^ 2 := by
    simp [Finset.card_product]; ring
  rw [← h2]; exact_mod_cast h1

theorem sqrt_le (N T : ℕ) (f : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T) (X : ℝ) (hX : (N : ℝ) ≤ X) :
    Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) ≤ X ^ 2 := by
  obtain ⟨q0, q1⟩ := q_bounds N f hN
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX0 : 0 ≤ X := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have a1 : (N : ℝ) ^ 3 * collisionProb N f / (T : ℝ) ≤ (N : ℝ) ^ 3 * collisionProb N f := by
    apply div_le_self (by positivity) hT'
  have a2 : (N : ℝ) ^ 3 * collisionProb N f ≤ (N : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith
  have a3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
    have : (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * N := by ring
    rw [this]; have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith
  have a4 : (N : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by positivity) hX 4
  have : (X ^ 2) ^ 2 = X ^ 4 := by ring
  rw [this]; linarith

theorem main_real (C : ℝ) (e N T R : ℕ) (f : ℕ → ℕ) (hC : 0 < C) (hN : 1 ≤ N) (hNR : N ≤ 4 * R)
    (hT : 1 ≤ T) :
    C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + gS C e N T f) ≤
      (((⌈C⌉₊ + 1) ^ 2 * (4 * R + 2) ^ (2 * e + 4) : ℕ) : ℝ) := by
  set X : ℝ := 4 * (R : ℝ) + 2 with hXdef
  have hNX : (N : ℝ) + 2 ≤ X := by
    have : (N : ℝ) ≤ 4 * (R : ℝ) := by exact_mod_cast hNR
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLX : Real.log ((N : ℝ) + 2) ≤ X := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) + 2 by linarith)
    linarith
  have hLe : Real.log ((N : ℝ) + 2) ^ e ≤ X ^ e := pow_le_pow_left₀ hL0 hLX e
  have hLe0 : 0 ≤ Real.log ((N : ℝ) + 2) ^ e := by positivity
  have hS := sqrt_le N T f hN hT X (by linarith)
  have hS0 : 0 ≤ Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) := Real.sqrt_nonneg _
  have hXe1 : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hgS0 : 0 ≤ gS C e N T f := by unfold gS; positivity
  have hgS : gS C e N T f ≤ C * X ^ (e + 2) := by
    unfold gS
    have : C * X ^ (e + 2) = C * X ^ e * X ^ 2 := by ring
    rw [this]
    have h1 : C * Real.log ((N : ℝ) + 2) ^ e ≤ C * X ^ e := mul_le_mul_of_nonneg_left hLe hC.le
    exact mul_le_mul h1 hS hS0 (by positivity)
  have hXe2 : X ≤ X ^ (e + 2) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (e + 2) := pow_le_pow_right₀ hX1 (by omega)
  have hsum : (N : ℝ) + gS C e N T f ≤ (1 + C) * X ^ (e + 2) := by nlinarith
  have hsum0 : 0 ≤ (N : ℝ) + gS C e N T f := by linarith
  have hA : C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + gS C e N T f) ≤
      C * X ^ e * ((1 + C) * X ^ (e + 2)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hLe hC.le) hsum hsum0 (by positivity)
  have hc : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  set c : ℝ := (⌈C⌉₊ : ℝ) + 1 with hc'
  have hCc : C ≤ c := by linarith
  have hCc1 : 1 + C ≤ c := by linarith
  have hB : C * X ^ e * ((1 + C) * X ^ (e + 2)) ≤ c ^ 2 * X ^ (2 * e + 2) := by
    have : C * X ^ e * ((1 + C) * X ^ (e + 2)) = (C * (1 + C)) * X ^ (2 * e + 2) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sq]; exact mul_le_mul hCc hCc1 (by linarith) (by linarith)
  have hD : c ^ 2 * X ^ (2 * e + 2) ≤ c ^ 2 * X ^ (2 * e + 4) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 (by omega)) (by positivity)
  have hcast : (((⌈C⌉₊ + 1) ^ 2 * (4 * R + 2) ^ (2 * e + 4) : ℕ) : ℝ) = c ^ 2 * X ^ (2 * e + 4) := by
    push_cast; rfl
  rw [hcast]; linarith

end RS3_PR9a

theorem solution (C : ℝ) (e N T R W : ℕ) (f : ℕ → ℕ) (hC : 0 < C) (hN : 1 ≤ N) (hNR : N ≤ 4 * R)
    (hT : 1 ≤ T) (hW : (⌈C⌉₊ + 1) ^ 2 * (4 * R + 2) ^ (2 * e + 4) ≤ 2 ^ W) :
    gTP C e N T f ≤ 2 ^ W := by
  unfold gTP
  apply le_trans _ hW
  apply Nat.ceil_le.mpr
  exact RS3_PR9a.main_real C e N T R f hC hN hNR hT
