-- Prove2me | solution 1 for Young.Hybrid.aSmall_term_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:09:21.036525+00:00
-- url     : https://prove2.me/submissions/97c5457b-c680-4788-8722-02e71e984939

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
import Theorems.hex_06.hex_ef.Thm_Young_Hybrid_char_eq_indC
import Theorems.hex_2a.hex_8e.Thm_Young_Hybrid_coprime_mOne_mTwo
import Theorems.hex_14.hex_b8.Thm_Young_Hybrid_dvd_sub_detect
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_12.hex_d5.Thm_Young_Hybrid_pair_facts
import Mathlib

/-!
# The key Möbius identity for the main term (blueprint, Section 5.5)

For coprime `g, k` and `D ≠ 0`,
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} [d k r₀ ∣ D] F(d r₀) = ∑_{r ∣ k^∞} [k r ∣ D] F(r)`.
Grouping by `n = d r₀`, the weight of `n` is `∑_{d ∣ (g, n)} μ(d) = [(g, n) = 1]`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid



theorem coprime_of_smooth {k g n : ℕ} (hgk : Nat.Coprime g k)
    (hs : ∀ p, p.Prime → p ∣ n → p ∣ k) : Nat.Coprime g n := by
  refine Nat.coprime_of_dvd fun p hp hpg hpn ↦ ?_
  have := Nat.dvd_gcd hpg (hs p hp hpn)
  rw [hgk] at this
  exact hp.not_dvd_one this



theorem indC_eq_dvd {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    indC m₁ m₂ ℓ = if ℓ ∣ m₁ - m₂ then 1 else 0 := by
  rw [← char_eq_indC hℓ, dvd_sub_detect hc hlt hℓ]











theorem indCond_iff {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    (Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂) ↔ ℓ ∣ m₁ - m₂ := by
  have h := indC_eq_dvd hc hlt hℓ
  unfold indC at h
  by_cases h1 : Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂
  · rw [if_pos h1] at h
    by_cases h2 : ℓ ∣ m₁ - m₂
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · rw [if_neg h2] at h; exact absurd h one_ne_zero
  · rw [if_neg h1] at h
    by_cases h2 : ℓ ∣ m₁ - m₂
    · rw [if_pos h2] at h; exact absurd h.symm one_ne_zero
    · exact ⟨fun h' ↦ absurd h' h1, fun h' ↦ absurd h' h2⟩

theorem char_mul_conj_eq_one {c g : ℕ} (χ : DirichletCharacter ℂ c) (hgc : Nat.Coprime g c) :
    χ g * conj (χ g) = 1 := by
  have hu : IsUnit (g : ZMod c) := (ZMod.isUnit_iff_coprime g c).2 hgc
  rw [mul_conj, normSq_eq_norm_sq, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit]
  simp

theorem kap0_congr {c K K' : ℕ} (h : K.primeFactors = K'.primeFactors) : kap0 c K = kap0 c K' := by
  unfold kap0 deltaFac
  rw [h]



theorem orthCond_iff_dvd {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hlt : y.1 * x.2 < x.1 * y.2) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hg : Nat.Coprime (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) ℓ) :
    orthCond ℓ x y ↔ ℓ ∣ mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
      mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  have hm : m₂ < m₁ := by
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  rw [← indCond_iff (coprime_mOne_mTwo hx hy) hm hℓ]
  unfold orthCond
  rw [h1, h2]
  have hu : IsUnit (G : ZMod ℓ) := (ZMod.isUnit_iff_coprime G ℓ).2 hg
  push_cast
  constructor
  · rintro ⟨hc, he⟩
    exact ⟨Nat.Coprime.coprime_mul_left hc, hu.mul_left_cancel he⟩
  · rintro ⟨hc, he⟩
    exact ⟨Nat.coprime_mul_iff_left.2 ⟨hg, hc⟩, by rw [he]⟩

theorem coprime_gcd_k {x y : ℕ × ℕ} {k : ℕ} (hxk : Nat.Coprime (x.1 * x.2) k) :
    Nat.Coprime (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) k :=
  Nat.Coprime.coprime_dvd_left (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hxk











end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **One term of `a_small` in reduced coordinates.** -/
theorem solution {N Y : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hlt : y.1 * x.2 < x.1 * y.2) {k : ℕ} (hk : k ≠ 0) (hxk : Nat.Coprime (x.1 * x.2) k)
    (χ : Σ j : ℕ, DirichletCharacter ℂ j) {r : ℕ} (hr : r ≠ 0) :
    (if smallCond Y k r χ x y then
      kap0 χ.1 (k * (x.1 * x.2 * y.1 * y.2)) *
        ((χ.2 x.1 * conj (χ.2 x.2)) * conj (χ.2 y.1 * conj (χ.2 y.2))) else 0) =
    if ((χ.1 * r : ℕ) : ℝ) ≤ Y ∧ (∀ p, p.Prime → p ∣ r → p ∣ k) ∧
        Nat.Coprime χ.1 (k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)) ∧
        k * r ∣ mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y - mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
    then kap0 χ.1 (k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)) *
        (χ.2 (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) *
          conj (χ.2 (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)))
    else 0 := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  have hgk := coprime_gcd_k (y := y) hxk
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  have hprod : x.1 * x.2 * y.1 * y.2 = G * G * (m₁ * m₂) := by
    rw [show x.1 * x.2 * y.1 * y.2 = (x.1 * y.2) * (y.1 * x.2) by ring, h1, h2]; ring
  have hm1 : m₁ ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; have := Nat.mul_pos hx1 hy2; omega
  have hm2 : m₂ ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; have := Nat.mul_pos hy1 hx2; omega
  have hcop : ∀ c : ℕ, Nat.Coprime c (k * (x.1 * x.2 * y.1 * y.2)) ↔
      Nat.Coprime c (k * G * (m₁ * m₂)) := by
    intro c
    rw [hprod]
    simp only [Nat.coprime_mul_iff_right]
    tauto
  have hkey : smallCond Y k r χ x y ↔ ((χ.1 * r : ℕ) : ℝ) ≤ Y ∧ (∀ p, p.Prime → p ∣ r → p ∣ k) ∧
      Nat.Coprime χ.1 (k * G * (m₁ * m₂)) ∧ k * r ∣ m₁ - m₂ := by
    unfold smallCond
    constructor
    · rintro ⟨hA, hO, hC, hS⟩
      have hgr : Nat.Coprime G (r * k) := Nat.Coprime.mul_right (coprime_of_smooth hgk hS) hgk
      rw [orthCond_iff_dvd hx hy hlt (mul_ne_zero hr hk) hgr, mul_comm] at hO
      exact ⟨hA, hS, (hcop _).1 hC, hO⟩
    · rintro ⟨hA, hS, hC, hO⟩
      have hgr : Nat.Coprime G (r * k) := Nat.Coprime.mul_right (coprime_of_smooth hgk hS) hgk
      refine ⟨hA, ?_, (hcop _).2 hC, hS⟩
      rw [orthCond_iff_dvd hx hy hlt (mul_ne_zero hr hk) hgr, mul_comm]
      exact hO
  rw [if_congr hkey rfl rfl]
  split_ifs with h
  · have hpf : (k * (x.1 * x.2 * y.1 * y.2)).primeFactors = (k * G * (m₁ * m₂)).primeFactors := by
      have hG0 : G ≠ 0 := hG.ne'
      rw [hprod]
      simp only [Nat.primeFactors_mul, hk, hG0, hm1, hm2, mul_ne_zero_iff, ne_eq, not_false_eq_true,
        and_self]
      ext p; simp only [Finset.mem_union]; tauto
    rw [kap0_congr hpf]
    congr 1
    have hGc : Nat.Coprime G χ.1 := by
      have := h.2.2.1
      exact (Nat.Coprime.coprime_dvd_right ((Dvd.intro_left k rfl).trans (Dvd.intro _ rfl)) this).symm
    have e1 : χ.2 x.1 * χ.2 y.2 = χ.2 G * χ.2 m₁ := by rw [← map_mul, ← map_mul]; congr 1; push_cast; exact_mod_cast congrArg (Nat.cast (R := ZMod χ.1)) h1
    have e2 : χ.2 y.1 * χ.2 x.2 = χ.2 G * χ.2 m₂ := by rw [← map_mul, ← map_mul]; congr 1; push_cast; exact_mod_cast congrArg (Nat.cast (R := ZMod χ.1)) h2
    have hu := char_mul_conj_eq_one χ.2 hGc
    calc χ.2 x.1 * conj (χ.2 x.2) * conj (χ.2 y.1 * conj (χ.2 y.2))
        = (χ.2 x.1 * χ.2 y.2) * conj (χ.2 y.1 * χ.2 x.2) := by
          simp only [map_mul, Complex.conj_conj]; ring
      _ = (χ.2 G * conj (χ.2 G)) * (χ.2 m₁ * conj (χ.2 m₂)) := by
          rw [e1, e2, map_mul]; ring
      _ = _ := by rw [hu, one_mul]
  · rfl
