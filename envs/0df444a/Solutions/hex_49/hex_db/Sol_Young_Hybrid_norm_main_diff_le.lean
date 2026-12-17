-- Prove2me | solution 1 for Young.Hybrid.norm_main_diff_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:29:34.222175+00:00
-- url     : https://prove2.me/submissions/83d04d60-82ef-4f56-b669-d49a2f014c63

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
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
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
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_b7.hex_f0.Thm_Young_Hybrid_main_diff_sum_eq
import Theorems.hex_57.hex_88.Thm_Young_Hybrid_offD_add_conj_eq
import Theorems.hex_cd.hex_d0.Thm_Young_Hybrid_pairSumR_swap
import Mathlib

/-!
# The main-term difference (blueprint, Section 5.5)

`S^{(0)}_{≤Y} − (S^{(0)}_∞ + conj)` is split into its diagonal, the error sum `𝒟`, the sum
`S^{(0)}_{∞,2}` and the far part, each of which is bounded in the earlier files.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid





theorem pairSumR_add (N : ℝ) (α : ℕ × ℕ → ℂ) (R R' : ℕ → ℕ → ℕ → ℂ) :
    pairSumR N α (fun g m₁ m₂ ↦ R g m₁ m₂ + R' g m₁ m₂) = pairSumR N α R + pairSumR N α R' := by
  unfold pairSumR
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  ring







end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The main-term difference, split.** -/
theorem solution (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hk : k ≠ 0) (hY : Y ≤ 2 * Q)
    (hB : ⌊2 * Q⌋₊ ≤ B) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖ ≤
      ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
        ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ +
        ‖pairSumR N α (RD w T Y k B)‖ + 2 * ‖pairSumR N α (ROm w Q T Y k B J₀)‖ +
        2 * ‖pairSumR N α (Rfar w Q T Y k B J J₀)‖ := by
  intro Minf
  rw [main_diff_sum_eq w Q T N Y k B J α, offD_add_conj_eq w J₀ α hα hk hY hB hNB]
  have hsym : (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) =
      pairSumR N α (RD w T Y k B) +
        ((pairSumR N α (ROm w Q T Y k B J₀) + pairSumR N α (Rfar w Q T Y k B J J₀)) +
          conj (pairSumR N α (ROm w Q T Y k B J₀) + pairSumR N α (Rfar w Q T Y k B J J₀))) := by
    rw [← pairSumR_add, ← pairSumR_swap, ← pairSumR_add, ← pairSumR_add]
    unfold pairSumR Rsym
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [map_add]
  rw [hsym]
  set a := ∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x
  set b := ∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
  set D := pairSumR N α (RD w T Y k B)
  set O := pairSumR N α (ROm w Q T Y k B J₀)
  set F := pairSumR N α (Rfar w Q T Y k B J J₀)
  have h1 : ‖a + (D + ((O + F) + conj (O + F)) - b)‖ ≤ ‖a‖ + ‖b‖ + ‖D‖ + 2 * ‖O‖ + 2 * ‖F‖ := by
    have e1 := norm_add_le a (D + ((O + F) + conj (O + F)) - b)
    have e2 := norm_sub_le (D + ((O + F) + conj (O + F))) b
    have e3 := norm_add_le D ((O + F) + conj (O + F))
    have e4 := norm_add_le (O + F) (conj (O + F))
    have e5 := norm_add_le O F
    rw [RCLike.norm_conj] at e4
    linarith
  exact h1
