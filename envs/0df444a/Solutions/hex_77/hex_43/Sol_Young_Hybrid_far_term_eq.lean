-- Prove2me | solution 1 for Young.Hybrid.far_term_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:13:22.029322+00:00
-- url     : https://prove2.me/submissions/c2166dac-8dc3-47a1-80d2-4cc3da2a750b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_40.hex_b8.Thm_Young_Hybrid_hYc_sub_hJ
import Theorems.hex_45.hex_1c.Thm_Young_Hybrid_logRatio_eq_mOne_mTwo
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_12.hex_d5.Thm_Young_Hybrid_pair_facts
import Theorems.hex_45.hex_f9.Thm_Young_Hybrid_wGen_congr
import Mathlib

/-!
# The far part of the main-term difference (blueprint, Section 5.5)

The far weight `R_far` vanishes unless `m₁ − m₂ > 2^{J₀(g)}`. With `α` supported in a dyadic box
and `2^{J₀(g)} g ≥ 4 N₁ N₂ Lam`, such pairs have `log(m₁/m₂) > Lam`, so `W` is tiny there.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid



theorem wGen_zero (B k g m₁ m₂ : ℕ) : wGen B k g m₁ m₂ (fun _ _ _ ↦ 0) = 0 := by
  unfold wGen; simp













end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- The far weight vanishes unless `log(m₁/m₂) > Lam`. -/
theorem solution (w : YWeight) {N Q T Lam : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) {α : ℕ × ℕ → ℂ}
    {N₁ N₂ : ℝ} (hQ : 0 < Q) (hk : k ≠ 0) (hLam0 : 0 ≤ Lam) (hbox : BoxSupp α N₁ N₂)
    (hJ0 : ∀ g, J₀ g ≤ J) (hLam : ∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (J₀ g) * g)
    {Y : ℝ} (hYc : ∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam → 4 * 2 ^ (J₀ g + 1) / (k * Q) ≤ Y / g)
    {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    α x * conj (α y) * Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) =
      if Lam < |logRatio x y| then
        (if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
          wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) then 1 else 0) -
              hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
                mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c) -
              hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
                (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
                  mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c))
        else 0) * α x * conj (α y) * wHat w T (logRatio x y)
      else 0 := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 with hGd
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₁
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₂
  have hL : logRatio x y = Real.log m₁ - Real.log m₂ := (logRatio_eq_mOne_mTwo hx hy).symm
  by_cases hLamL : Lam < |logRatio x y|
  · rw [if_pos hLamL]
    unfold Rfar
    rw [← hL]
    split_ifs <;> ring
  · rw [if_neg hLamL]
    by_cases hax : α x = 0
    · simp [hax]
    by_cases hay : α y = 0
    · simp [hay]
    unfold Rfar
    split_ifs with hm
    · have hD1 : 1 ≤ m₁ - m₂ := by omega
      have hx1 : (x.1 : ℝ) < 2 * N₁ := (hbox x hax).2.1
      have hy2 : (y.2 : ℝ) < 2 * N₂ := (hbox y hay).2.2.2
      have hm1pos : 0 < m₁ := by omega
      have hm2pos : 0 < m₂ := by
        obtain ⟨hy1, -, -⟩ := mem_pairs hy
        obtain ⟨-, hx2', -⟩ := mem_pairs hx
        have : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2'
        rw [h2] at this; exact Nat.pos_of_mul_pos_left this
      have hm1R : (0 : ℝ) < m₁ := by exact_mod_cast hm1pos
      have hm2R : (0 : ℝ) < m₂ := by exact_mod_cast hm2pos
      have hGR : (1 : ℝ) ≤ G := by exact_mod_cast hG
      have hprod : (m₁ : ℝ) * G < 4 * N₁ * N₂ := by
        have e : (x.1 : ℝ) * y.2 = G * m₁ := by exact_mod_cast h1
        have hx0 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
        have hy0 : (0 : ℝ) ≤ y.2 := Nat.cast_nonneg _
        nlinarith
      have hlog : ((m₁ - m₂ : ℕ) : ℝ) / m₁ ≤ Real.log m₁ - Real.log m₂ := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hm1R hm2R)
        rw [Real.log_div hm1R.ne' hm2R.ne', inv_div] at this
        rw [Nat.cast_sub hm.le]
        calc ((m₁ : ℝ) - m₂) / m₁ = 1 - m₂ / m₁ := by field_simp
          _ ≤ _ := this
      have hLle : Real.log m₁ - Real.log m₂ ≤ Lam := by
        rw [← hL]; exact (le_abs_self _).trans (not_lt.1 hLamL)
      have hD1R : (1 : ℝ) ≤ ((m₁ - m₂ : ℕ) : ℝ) := by exact_mod_cast hD1
      have hGsmall : (G : ℝ) < 4 * N₁ * N₂ * Lam := by
        have h4 : 0 < 4 * N₁ * N₂ := by nlinarith
        have a : (G : ℝ) / (4 * N₁ * N₂) < 1 / m₁ := by
          rw [div_lt_div_iff₀ h4 hm1R]; linarith
        have b : 1 / (m₁ : ℝ) ≤ ((m₁ - m₂ : ℕ) : ℝ) / m₁ := by gcongr
        have c : (G : ℝ) / (4 * N₁ * N₂) < Lam := by linarith
        rwa [div_lt_iff₀ h4, mul_comm] at c
      by_cases hDJ : ((m₁ - m₂ : ℕ) : ℝ) ≤ 2 ^ (J₀ G)
      · rw [wGen_congr (h' := fun _ _ _ ↦ 0) fun d r c ↦ ?_, wGen_zero, mul_zero, mul_zero]
        rw [sub_eq_zero]
        exact hYc_sub_hJ hQ hk hD1 hDJ (hJ0 G) (hYc G hG hGsmall) (r * c)
      · exfalso
        push_neg at hDJ
        have hJ := hLam G hG
        have hLm : Lam * m₁ ≤ 2 ^ (J₀ G) := by
          have : Lam * m₁ * G ≤ 2 ^ (J₀ G) * G := by nlinarith
          exact le_of_mul_le_mul_right this (by linarith)
        have hlt : Lam < ((m₁ - m₂ : ℕ) : ℝ) / m₁ := by
          rw [lt_div_iff₀ hm1R]; linarith
        linarith
    · simp
