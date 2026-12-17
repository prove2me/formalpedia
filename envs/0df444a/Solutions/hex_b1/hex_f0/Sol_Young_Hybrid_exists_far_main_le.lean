-- Prove2me | solution 1 for Young.Hybrid.exists_far_main_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:14.366503+00:00
-- url     : https://prove2.me/submissions/63da56ea-aece-442c-b9c0-f1e800891b8c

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
import Theorems.hex_ee.hex_a8.Thm_Young_Hybrid_abs_omega0_le
import Theorems.hex_77.hex_43.Thm_Young_Hybrid_far_term_eq
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_25.hex_e1.Thm_Young_Hybrid_norm_kap0_le
import Theorems.hex_70.hex_81.Thm_Young_Hybrid_norm_sum_far_le
import Theorems.hex_8d.hex_a3.Thm_Young_Hybrid_norm_wGen_le
import Theorems.hex_12.hex_d5.Thm_Young_Hybrid_pair_facts
import Theorems.hex_da.hex_f1.Thm_Young_Hybrid_pair_size
import Mathlib

/-!
# The far part of the main-term difference (blueprint, Section 5.5)

The far weight `R_far` vanishes unless `m₁ − m₂ > 2^{J₀(g)}`. With `α` supported in a dyadic box
and `2^{J₀(g)} g ≥ 4 N₁ N₂ Lam`, such pairs have `log(m₁/m₂) > Lam`, so `W` is tiny there.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid





theorem norm_hJ_le (Q : ℝ) (k J D n : ℕ) : ‖hJ Q k J D n‖ ≤ J + 2 := by
  unfold hJ
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range (J + 2), ‖if ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0‖ ≤ 1 := by
    intro j _
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_omega0_le _
    · simp
  refine (sum_le_sum this).trans ?_
  simp

theorem norm_hOm_le (Q : ℝ) (k J₀ D : ℕ) (Yc : ℝ) (n : ℕ) : ‖hOm Q k J₀ D Yc n‖ ≤ J₀ + 2 := by
  unfold hOm
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range (J₀ + 2), ‖if 4 * 2 ^ j / (k * Q) < ((n : ℕ) : ℝ) ∧
      ((n : ℕ) : ℝ) ≤ Yc then (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)
      else 0‖ ≤ 1 := by
    intro j _
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_omega0_le _
    · simp
  refine (sum_le_sum this).trans ?_
  simp









end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The far part of the main difference.** -/
theorem solution (w : YWeight) (n : ℕ) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ 0 ≤ K₀ ∧ ∀ (N Q T Y Lam : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
      (N₁ N₂ : ℝ), 0 < Q → 0 < T → 0 < Lam → k ≠ 0 → 1 ≤ N → BoxSupp α N₁ N₂ →
      (∀ g, J₀ g ≤ J) → (∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (J₀ g) * g) →
      (∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam → 4 * 2 ^ (J₀ g + 1) / (k * Q) ≤ Y / g) →
      ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
          Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
        (N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
          (C * T / T ^ n / Lam ^ n) * (#(pairs N) * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
  obtain ⟨C, hC, hfar⟩ := norm_sum_far_le w n
  obtain ⟨K₀, hK₀, hκ⟩ := norm_kap0_le
  refine ⟨C, K₀, hC, hK₀.le, fun N Q T Y Lam k B J J₀ α N₁ N₂ hQ hT hLam hk hN hbox hJ0 hLJ hYc ↦ ?_⟩
  set cF : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y ↦
    if x ∈ pairs N ∧ y ∈ pairs N ∧
        mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
      wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
        (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
        (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) then 1 else 0) -
          hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c) -
          hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
              mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c))
    else 0 with hcF
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hKc : ∀ x y, ‖cF x y‖ ≤ N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5)))) := by
    intro x y
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have hpos : 0 ≤ N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5)))) := by
      positivity
    simp only [hcF]
    split_ifs with h
    · obtain ⟨hx, hy, hm⟩ := h
      obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
      obtain ⟨sG, s1, s2⟩ := pair_size hx hy
      have hm1 : 0 < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by omega
      have hm2 : 0 < mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
        obtain ⟨hy1, -, -⟩ := mem_pairs hy
        obtain ⟨-, hx2, -⟩ := mem_pairs hx
        have : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2
        rw [h2] at this; exact Nat.pos_of_mul_pos_left this
      refine (norm_wGen_le (Kκ := K₀ * B * (k * N ^ 5)) (H := 2 * J + 5) ?_ ?_).trans ?_
      · intro c hc hcB
        have hK0 : k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            ≠ 0 := by positivity
        refine (hκ c _ (by omega) hK0).trans ?_
        have hcR : (c : ℝ) ≤ B := by exact_mod_cast hcB
        have hKR : ((k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y *
              mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) : ℕ) : ℝ) ≤ k * N ^ 5 := by
          push_cast
          have a : ((Nat.gcd x.1 y.1 : ℕ) : ℝ) * (Nat.gcd x.2 y.2 : ℕ) ≤ N := by
            have := sG; push_cast at this; exact this
          have hk0 : (0 : ℝ) ≤ k := by positivity
          calc (k : ℝ) * ((Nat.gcd x.1 y.1 : ℕ) * (Nat.gcd x.2 y.2 : ℕ)) *
                ((mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) *
                  (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ))
              ≤ k * N * (N ^ 2 * N ^ 2) := by gcongr
            _ = k * N ^ 5 := by ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left hcR hK₀.le) hKR (Nat.cast_nonneg _)
          (by positivity)
      · intro d r c
        set a := (if ((r * c : ℕ) : ℝ) ≤ Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) then (1 : ℂ)
          else 0)
        have e1 : ‖a‖ ≤ 1 := by simp only [a]; split_ifs <;> simp
        have e2 := norm_hJ_le Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c)
        have e3 := norm_hOm_le Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c)
        have e4 : (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) : ℝ) ≤ J := by exact_mod_cast hJ0 _
        have e5 := norm_sub_le (a - hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c))
          (hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
              mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c))
        have e6 := norm_sub_le a (hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c))
        linarith
      · have hdiv : (#(Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2).divisors : ℝ) ≤ N :=
          (by exact_mod_cast Nat.card_divisors_le_self _ : (#(Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2).divisors : ℝ)
            ≤ ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)).trans sG
        have : 0 ≤ B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))) := by positivity
        exact mul_le_mul_of_nonneg_right hdiv this
    · rw [norm_zero]; exact hpos
  have heq : ∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
      Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, if Lam < |logRatio x y| then
        cF x y * α x * conj (α y) * wHat w T (logRatio x y) else 0 := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    rw [far_term_eq w J₀ hQ hk hLam.le hbox hJ0 hLJ hYc hx hy]
    split_ifs with h1 h2
    · simp only [hcF, if_pos (And.intro hx (And.intro hy h2))]
    · simp only [hcF]
      rw [if_neg (show ¬(x ∈ pairs N ∧ y ∈ pairs N ∧ mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
        mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) from fun h ↦ h2 h.2.2)]
    · rfl
  rw [heq]
  exact hfar T Lam N _ α cF hT hLam hKc
