-- Prove2me | solution 1 for Young.Hybrid.main_diff_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:46.087209+00:00
-- url     : https://prove2.me/submissions/2f0be4de-a6c0-4304-ac65-adc4bacf7200

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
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
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_07.hex_92.Thm_Young_Hybrid_aSmall_swap
import Theorems.hex_79.hex_81.Thm_Young_Hybrid_coprime_of_mem_pairs
import Theorems.hex_9d.hex_2a.Thm_Young_Hybrid_crossGcd_eq
import Theorems.hex_d3.hex_f9.Thm_Young_Hybrid_cross_div_eq
import Theorems.hex_5d.hex_c3.Thm_Young_Hybrid_eq_of_mul_eq
import Theorems.hex_9a.hex_80.Thm_Young_Hybrid_logRatio_comm
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_ce.hex_6a.Thm_Young_Hybrid_wHat_neg
import Mathlib

/-!
# The two residue terms as pair sums (blueprint, Section 5.5)

Both residue terms, `S^{(0)}_{≤Y}` (`smallPart … mainF`) and the residue part of `O₊`
(`mainInfF`), are written as `Q k w̃(1) P(1) Σ_{x,y} α_x \bar α_y W(log(a₁b₂/a₂b₁)) A(x, y)` with
explicit per-pair weights `aSmall` and `aInf`, built from the common kernel
`κ₀(c, K) = ν_c(1) δ^{(c)}_K(1) / φ(c)`.

* `mellinW_wDual_one`: `w̃^♯(1) = 2 w̃(1)`, so the prefactors `(Qk/2) w̃^♯(1)` and `Qk w̃(1)` agree.
* `smallPart_main_eq`: the pair form of `S^{(0)}_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid










section inf
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius











end inf


theorem div_lt_div_iff_of_dvd' {a b c : ℕ} (hc : 0 < c) (ha : c ∣ a) (hb : c ∣ b) :
    a / c < b / c ↔ a < b := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc]
  exact (Nat.mul_lt_mul_left hc).symm

theorem mTwo_lt_mOne_iff {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y ↔
      y.1 * x.2 < x.1 * y.2 := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  have hg : 0 < crossGcd x y := by rw [crossGcd_eq hx hy]; positivity
  have hd1 : crossGcd x y ∣ x.1 * y.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd2 : crossGcd x y ∣ y.1 * x.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [← h1, ← h2]
  exact div_lt_div_iff_of_dvd' hg hd2 hd1













theorem termS_swap (w : YWeight) (Q T Y : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (x y : ℕ × ℕ) :
    α y * conj (α x) * wHat w T (logRatio y x) * aSmall Q Y k y x =
      conj (α x * conj (α y) * wHat w T (logRatio x y) * aSmall Q Y k x y) := by
  rw [logRatio_comm, wHat_neg, aSmall_swap]
  simp only [map_mul, Complex.conj_conj]
  ring





end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem solution (w : YWeight) (Q T N Y : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    (∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf) =
      (∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x) +
        (offD w Q T N Y k B J α + conj (offD w Q T N Y k B J α)) := by
  intro Minf
  set tS : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y ↦
    α x * conj (α y) * wHat w T (logRatio x y) * aSmall Q Y k x y with htS
  have hM : Minf = ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y else 0 := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    rw [if_congr (mTwo_lt_mOne_iff hx hy) rfl rfl]
  have split : ∀ x y : ℕ × ℕ, tS x y =
      (if x.1 * y.2 = y.1 * x.2 then tS x y else 0) +
      (if y.1 * x.2 < x.1 * y.2 then tS x y else 0) +
      (if x.1 * y.2 < y.1 * x.2 then tS x y else 0) := by
    intro x y
    rcases lt_trichotomy (x.1 * y.2) (y.1 * x.2) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then tS x y else 0) = ∑ x ∈ pairs N, tS x x := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_eq_single x]
    · rw [if_pos rfl]
    · intro y hy hyx
      rw [if_neg]
      intro h
      exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
    · intro hx'; exact absurd hx hx'
  have hneg : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 < y.1 * x.2 then tS x y else 0) =
      conj (∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then tS x y else 0) := by
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have := termS_swap w Q T Y k α y x
    split_ifs <;> simp [htS, this]
  have hoff : (∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then tS x y else 0) -
      Minf = offD w Q T N Y k B J α := by
    rw [hM, ← sum_sub_distrib]
    unfold offD
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · simp only [htS]; ring
    · simp
  rw [show (∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
      aSmall Q Y k u v) = ∑ x ∈ pairs N, ∑ y ∈ pairs N, tS x y from rfl]
  rw [show ∑ x ∈ pairs N, ∑ y ∈ pairs N, tS x y = _ from
    sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ split x y]
  simp only [sum_add_distrib]
  rw [hdiag, hneg, ← hoff, map_sub]
  ring
