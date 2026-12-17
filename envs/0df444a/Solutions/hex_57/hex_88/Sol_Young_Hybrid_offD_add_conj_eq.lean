-- Prove2me | solution 1 for Young.Hybrid.offD_add_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:20:07.441151+00:00
-- url     : https://prove2.me/submissions/6db1fb0d-64d6-4509-be45-54a97f198e41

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
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9a.hex_ed.Thm_Young_Hybrid_aInf_eq_wGen
import Theorems.hex_d3.hex_f6.Thm_Young_Hybrid_aSmall_eq_wGen
import Theorems.hex_09.hex_d6.Thm_Young_Hybrid_conj_kap0
import Theorems.hex_79.hex_81.Thm_Young_Hybrid_coprime_of_mem_pairs
import Theorems.hex_5d.hex_c3.Thm_Young_Hybrid_eq_of_mul_eq
import Theorems.hex_45.hex_1c.Thm_Young_Hybrid_logRatio_eq_mOne_mTwo
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_2f.hex_4f.Thm_Young_Hybrid_mem_pairs_iff
import Theorems.hex_12.hex_d5.Thm_Young_Hybrid_pair_facts
import Theorems.hex_45.hex_f9.Thm_Young_Hybrid_wGen_congr
import Theorems.hex_20.hex_d9.Thm_Young_Hybrid_wGen_sub
import Theorems.hex_ce.hex_6a.Thm_Young_Hybrid_wHat_neg
import Mathlib

/-!
# Generic reduction of a pair sum to bilinear forms (blueprint, Section 5.5)

For any weight `R(g; m₁, m₂)`, the pair sum `Σ_{x,y} α_x \bar α_y R(g, m₁, m₂)` at the true gcds
`g = (x₁, y₁)(x₂, y₂)` is the Möbius combination over `(g₁, g₂, e₁, e₂)` of the bilinear forms
`Σ_{u,v ∈ pairs(N/(g₁g₂))} A_u \bar A_v R(g₁g₂, u₁v₂, v₁u₂)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid



theorem indC_comm (m₁ m₂ ℓ : ℕ) : indC m₁ m₂ ℓ = indC m₂ m₁ ℓ := by
  unfold indC
  have : Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂ ↔ Nat.Coprime m₁ ℓ ∧ (m₂ : ZMod ℓ) = m₁ := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rw [← ZMod.isUnit_iff_coprime, h2, ZMod.isUnit_iff_coprime]; exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rw [← ZMod.isUnit_iff_coprime, h2, ZMod.isUnit_iff_coprime]; exact h1
  rw [if_congr this rfl rfl]

theorem conj_indC (m₁ m₂ ℓ : ℕ) : conj (indC m₁ m₂ ℓ) = indC m₁ m₂ ℓ := by
  unfold indC; split_ifs <;> simp

theorem wGen_add (B k g m₁ m₂ : ℕ) (h h' : ℕ → ℕ → ℕ → ℂ) :
    wGen B k g m₁ m₂ h + wGen B k g m₁ m₂ h' = wGen B k g m₁ m₂ (fun d r c ↦ h d r c + h' d r c) := by
  unfold wGen
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring



open scoped Classical in
theorem wGen_swap (B k g m₁ m₂ : ℕ) {h : ℕ → ℕ → ℕ → ℂ} (hh : ∀ d r c, conj (h d r c) = h d r c) :
    wGen B k g m₂ m₁ h = conj (wGen B k g m₁ m₂ h) := by
  unfold wGen
  rw [map_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [map_mul, map_sum, map_intCast]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show k * g * (m₂ * m₁) = k * g * (m₁ * m₂) by ring]
  split_ifs
  · simp only [map_mul, conj_indC, conj_kap0, hh, Complex.conj_conj]
    rw [indC_comm m₂ m₁]
    ring
  · simp











theorem RD_swap (w : YWeight) (T Y : ℝ) (k B : ℕ) (g m₁ m₂ : ℕ) :
    RD w T Y k B g m₂ m₁ = conj (RD w T Y k B g m₁ m₂) := by
  unfold RD
  rw [map_mul, ← wHat_neg, neg_sub, wGen_swap]
  intro d r c
  unfold hDw
  split_ifs <;> simp

open scoped Classical in
/-- **The per-pair decomposition** for `y₁x₂ < x₁y₂`:
`W (a_small − a_∞) = R_𝒟 + R_Ω + R_far` at the true gcd. -/
theorem pair_decomp (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) {x y : ℕ × ℕ}
    (hx : x ∈ pairs N) (hy : y ∈ pairs N) (hlt : y.1 * x.2 < x.1 * y.2) (hk : k ≠ 0)
    (hxk : Nat.Coprime (x.1 * x.2) k) (hY : Y ≤ 2 * Q) (hB : ⌊2 * Q⌋₊ ≤ B) (hDB : x.1 * y.2 ≤ B) :
    wHat w T (logRatio x y) * (aSmall Q Y k x y - aInf Q k B J x y) =
      RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
        ROm w Q T Y k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
        Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  have hm : mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  rw [aSmall_eq_wGen hx hy hlt hk hxk hY hB hDB, aInf_eq_wGen, ← logRatio_eq_mOne_mTwo hx hy]
  unfold RD ROm Rfar
  rw [if_pos hm, if_pos hm, ← mul_add, ← mul_add, wGen_sub, wGen_add, wGen_add]
  congr 1
  refine wGen_congr fun d r c ↦ ?_
  unfold hDw
  ring




theorem Rsym_self (w : YWeight) (Q T Y : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m : ℕ) :
    Rsym w Q T Y k B J J₀ g m m = 0 := by
  unfold Rsym ROm Rfar
  simp

theorem Rsym_swap (w : YWeight) (Q T Y : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) :
    Rsym w Q T Y k B J J₀ g m₂ m₁ = conj (Rsym w Q T Y k B J J₀ g m₁ m₂) := by
  unfold Rsym
  simp only [map_add, Complex.conj_conj]
  ring



end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The symmetrised off-diagonal main difference as one pair sum.** -/
theorem solution (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hk : k ≠ 0) (hY : Y ≤ 2 * Q)
    (hB : ⌊2 * Q⌋₊ ≤ B) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    offD w Q T N Y k B J α + conj (offD w Q T N Y k B J α) =
      (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) -
      ∑ x ∈ pairs N, α x * conj (α x) *
        RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
          (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
          (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x) := by
  set G : ℕ × ℕ → ℕ × ℕ → ℕ := fun x y ↦ Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 with hGd
  set M1 : ℕ × ℕ → ℕ × ℕ → ℕ := fun x y ↦ mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hM1
  set M2 : ℕ × ℕ → ℕ × ℕ → ℕ := fun x y ↦ mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hM2
  set tF : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y ↦ α x * conj (α y) *
    (RD w T Y k B (G x y) (M1 x y) (M2 x y) + Rsym w Q T Y k B J J₀ (G x y) (M1 x y) (M2 x y))
    with htF
  have hGs : ∀ x y, G y x = G x y := fun x y ↦ by simp only [hGd, Nat.gcd_comm]
  have hM1s : ∀ x y, M1 y x = M2 x y := fun x y ↦ by simp only [hM1, hM2, Nat.gcd_comm]; rfl
  have hM2s : ∀ x y, M2 y x = M1 x y := fun x y ↦ by simp only [hM1, hM2, Nat.gcd_comm]; rfl
  have tFs : ∀ a b, tF b a = conj (tF a b) := by
    intro a b
    simp only [htF]
    rw [hGs a b, hM1s a b, hM2s a b, RD_swap, Rsym_swap]
    simp only [map_mul, map_add, Complex.conj_conj]
    ring
  -- the lower part is `offD`
  have hlow : ∀ x ∈ pairs N, ∀ y ∈ pairs N, y.1 * x.2 < x.1 * y.2 →
      tF x y = α x * conj (α y) * wHat w T (logRatio x y) *
        (aSmall Q Y k x y - aInf Q k B J x y) := by
    intro x hx y hy hlt
    obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
    have hm : M2 x y < M1 x y := by
      simp only [hM1, hM2]; rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    by_cases hax : α x = 0
    · simp [htF, hax]
    have hxk : Nat.Coprime (x.1 * x.2) k := by by_contra h; exact hax (hα x h)
    have hDB : x.1 * y.2 ≤ B := by
      obtain ⟨hx1, -, -⟩ := mem_pairs hx
      have a1 : x.1 ≤ ⌊N⌋₊ := ((mem_pairs_iff.1 hx).1).2
      have a2 : y.2 ≤ ⌊N⌋₊ := ((mem_pairs_iff.1 hy).2.1).2
      exact (Nat.mul_le_mul a1 a2).trans hNB
    rw [mul_assoc (α x * conj (α y)), pair_decomp w J₀ hx hy hlt hk hxk hY hB hDB]
    simp only [htF]
    congr 1
    unfold Rsym
    have e1 : ROm w Q T Y k B J₀ (G x y) (M2 x y) (M1 x y) = 0 := by
      unfold ROm; rw [if_neg (not_lt.2 hm.le)]
    have e2 : Rfar w Q T Y k B J J₀ (G x y) (M2 x y) (M1 x y) = 0 := by
      unfold Rfar; rw [if_neg (not_lt.2 hm.le)]
    rw [e1, e2]; simp only [add_zero, _root_.map_zero]
    exact (add_assoc _ _ _).symm
  have split : ∀ x y : ℕ × ℕ, tF x y =
      (if x.1 * y.2 = y.1 * x.2 then tF x y else 0) +
      (if y.1 * x.2 < x.1 * y.2 then tF x y else 0) +
      (if x.1 * y.2 < y.1 * x.2 then tF x y else 0) := by
    intro x y
    rcases lt_trichotomy (x.1 * y.2) (y.1 * x.2) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then tF x y else 0) =
      ∑ x ∈ pairs N, α x * conj (α x) * RD w T Y k B (G x x) (M1 x x) (M2 x x) := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_eq_single x]
    · rw [if_pos rfl]
      simp only [htF]
      rw [show M2 x x = M1 x x from rfl, Rsym_self, add_zero]
    · intro y hy hyx
      rw [if_neg]
      intro h
      exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
    · intro hx'; exact absurd hx hx'
  have hlowS : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if y.1 * x.2 < x.1 * y.2 then tF x y else 0) = offD w Q T N Y k B J α := by
    unfold offD
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    split_ifs with h
    · rw [hlow x hx y hy h]
    · rfl
  have hupS : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 < y.1 * x.2 then tF x y else 0) = conj (offD w Q T N Y k B J α) := by
    rw [← hlowS, sum_comm, map_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    split_ifs with h
    · exact tFs y x
    · simp
  rw [show (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, tF x y from rfl]
  rw [show ∑ x ∈ pairs N, ∑ y ∈ pairs N, tF x y = _ from
    sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ split x y]
  simp only [sum_add_distrib]
  rw [hdiag, hlowS, hupS]
  ring
