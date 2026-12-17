-- Prove2me | solution 1 for Young.Hybrid.sum_moebius_smooth_kg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:05.314691+00:00
-- url     : https://prove2.me/submissions/d764405a-b4b5-4c1e-9443-2f4e85170a4d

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
import Theorems.hex_2e.hex_8b.Thm_Young_Hybrid_sum_moebius_divisors_eq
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

theorem smooth_of_smooth_coprime {k g n : ℕ} (hs : ∀ p, p.Prime → p ∣ n → p ∣ k * g)
    (hc : Nat.Coprime g n) : ∀ p, p.Prime → p ∣ n → p ∣ k := by
  intro p hp hpn
  rcases (Nat.Prime.dvd_mul hp).1 (hs p hp hpn) with h | h
  · exact h
  · exact absurd (Nat.dvd_gcd h hpn) (by rw [hc]; exact hp.not_dvd_one)

theorem coprime_of_smooth {k g n : ℕ} (hgk : Nat.Coprime g k)
    (hs : ∀ p, p.Prime → p ∣ n → p ∣ k) : Nat.Coprime g n := by
  refine Nat.coprime_of_dvd fun p hp hpg hpn ↦ ?_
  have := Nat.dvd_gcd hpg (hs p hp hpn)
  rw [hgk] at this
  exact hp.not_dvd_one this





































end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The key identity, in the form used for the main term.** -/
theorem solution {k g D B : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hD : D ≠ 0)
    (hgk : Nat.Coprime g k) (hDB : D ≤ B) (F : ℕ → ℂ) :
    ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ r₀ ∈ Icc 1 B,
        (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ d * k * r₀ ∣ D then F (d * r₀) else 0) =
      ∑ r ∈ Icc 1 B, if (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ k * r ∣ D then F r else 0 := by
  set P := (g.divisors ×ˢ Icc 1 B).filter fun x : ℕ × ℕ ↦
    (∀ p, p.Prime → p ∣ x.2 → p ∣ k * g) ∧ x.1 * k * x.2 ∣ D with hP
  set Tn := (Icc 1 B).filter fun n ↦ (∀ p, p.Prime → p ∣ n → p ∣ k * g) ∧ k * n ∣ D with hTn
  have h1 : ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ r₀ ∈ Icc 1 B,
      (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ d * k * r₀ ∣ D then F (d * r₀) else 0) =
      ∑ x ∈ P, (μ x.1 : ℂ) * F (x.1 * x.2) := by
    rw [hP, sum_filter, sum_product]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  have hmaps : ∀ x ∈ P, x.1 * x.2 ∈ Tn := by
    intro x hx
    simp only [hP, mem_filter, mem_product, mem_Icc] at hx
    obtain ⟨⟨hd, hr⟩, hs, hdiv⟩ := hx
    have hd0 : x.1 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hkn : k * (x.1 * x.2) ∣ D := by
      have : k * (x.1 * x.2) = x.1 * k * x.2 := by ring
      rw [this]; exact hdiv
    have hn1 : 1 ≤ x.1 * x.2 := Nat.mul_pos (Nat.pos_of_ne_zero hd0) hr.1
    have hnD : x.1 * x.2 ≤ D :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) ((Dvd.intro_left k rfl).trans hkn))
    simp only [hTn, mem_filter, mem_Icc]
    refine ⟨⟨hn1, hnD.trans hDB⟩, fun p hp hpn ↦ ?_, hkn⟩
    rcases (Nat.Prime.dvd_mul hp).1 hpn with h | h
    · exact (h.trans (Nat.dvd_of_mem_divisors hd)).trans (Dvd.intro_left k rfl)
    · exact hs p hp h
  rw [h1, ← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ n ∈ Tn, ∑ x ∈ P with x.1 * x.2 = n, (μ x.1 : ℂ) * F (x.1 * x.2) =
      F n * ∑ d ∈ (Nat.gcd g n).divisors, (μ d : ℂ) := by
    intro n hn
    simp only [hTn, mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnB⟩, hns, hkn⟩ := hn
    rw [mul_sum]
    refine sum_nbij' (fun x ↦ x.1) (fun d ↦ (d, n / d)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hP, mem_filter, mem_product] at hx
      obtain ⟨⟨⟨hd, -⟩, -⟩, hxn⟩ := hx
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) ⟨x.2, hxn.symm⟩,
        Nat.gcd_ne_zero_left hg⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hdg : d ∣ g := hd.1.trans (Nat.gcd_dvd_left g n)
      have hdn : d ∣ n := hd.1.trans (Nat.gcd_dvd_right g n)
      have hdr : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      simp only [hP, mem_filter, mem_product, Nat.mem_divisors, mem_Icc]
      refine ⟨⟨⟨⟨hdg, hg⟩, ?_, (Nat.div_le_self n d).trans hnB⟩, fun p hp hpn ↦
        hns p hp (hpn.trans (Nat.div_dvd_of_dvd hdn)), ?_⟩, hdr⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd0
      · have : d * k * (n / d) = k * (d * (n / d)) := by ring
        rw [this, hdr]; exact hkn
    · intro x hx
      simp only [hP, mem_filter, mem_product] at hx
      obtain ⟨⟨⟨hd, -⟩, -⟩, hxn⟩ := hx
      have hd0 : 0 < x.1 := Nat.pos_of_mem_divisors hd
      ext
      · rfl
      · simp only
        rw [← hxn, Nat.mul_div_cancel_left _ hd0]
    · intro d _
      rfl
    · intro x hx
      simp only [mem_filter] at hx
      rw [hx.2, mul_comm]
  rw [sum_congr rfl hfib]
  have hfin : ∀ n ∈ Tn, F n * ∑ d ∈ (Nat.gcd g n).divisors, (μ d : ℂ) =
      if Nat.Coprime g n then F n else 0 := by
    intro n _
    rw [sum_moebius_divisors_eq]
    by_cases h : Nat.Coprime g n
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; simp
  rw [sum_congr rfl hfin, hTn, sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  have e1 : ((∀ p, p.Prime → p ∣ n → p ∣ k * g) ∧ k * n ∣ D) ∧ Nat.Coprime g n ↔
      (∀ p, p.Prime → p ∣ n → p ∣ k) ∧ k * n ∣ D :=
    ⟨fun h ↦ ⟨smooth_of_smooth_coprime h.1.1 h.2, h.1.2⟩, fun h ↦
      ⟨⟨fun p hp hpn ↦ (h.1 p hp hpn).trans (Dvd.intro g rfl), h.2⟩, coprime_of_smooth hgk h.1⟩⟩
  rw [← ite_and, if_congr e1 rfl rfl]
