-- Prove2me | solution 1 for Young.Hybrid.sum_kap0_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:20:58.578426+00:00
-- url     : https://prove2.me/submissions/12cb6a13-b9aa-42c0-b970-f70a80ddf0c3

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
import Theorems.hex_0a.hex_e9.Thm_Young_Hybrid_card_dirichletCharacter
import Theorems.hex_7e.hex_82.Thm_Young_Hybrid_card_smooth_filter_le
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_66.hex_93.Thm_Young_Hybrid_norm_deltaFac_le
import Theorems.hex_9f.hex_b3.Thm_Young_Hybrid_norm_nuFac_le
import Mathlib

/-!
# The diagonal terms of the main-term difference (blueprint, Section 5.5)

`Σ_{r ∣ m^∞} Σ_{χ, c r ≤ Y} |κ₀(c, K)| ≪_ε Y^{1+2ε} m^ε K^ε`, which bounds both diagonals.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
theorem card_prim_le (j : ℕ) [NeZero j] :
    (#((univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)) : ℝ) ≤ j.totient := by
  have := card_filter_le (univ : Finset (DirichletCharacter ℂ j)) (·.IsPrimitive)
  rw [card_univ, card_dirichletCharacter] at this
  exact_mod_cast this







end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The basic diagonal count.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B m K : ℕ) (Y : ℝ), m ≠ 0 → K ≠ 0 → 1 ≤ Y →
      ∑ r ∈ Icc 1 B, ∑ x ∈ allPrim B,
        (if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ ((x.1 * r : ℕ) : ℝ) ≤ Y then ‖kap0 x.1 K‖ else 0) ≤
        C * Y ^ (1 + 2 * ε) * (m : ℝ) ^ ε * (K : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le hε
  obtain ⟨Cs, hCs, hs⟩ := card_smooth_filter_le hε
  refine ⟨Cs * (K₁ * K₂), by positivity, fun B m K Y hm hK hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  set M := Y * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) with hM
  have hM0 : 0 ≤ M := by positivity
  -- the bound for one character
  have hone : ∀ x ∈ allPrim B, ((x.1 : ℕ) : ℝ) ≤ Y →
      ‖kap0 x.1 K‖ ≤ (x.1.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) := by
    intro x hx hxY
    have hc := (mem_allPrim.1 hx).1
    have hc0 : x.1 ≠ 0 := by omega
    unfold kap0
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have a := h₁ x.1 hc0 1 (by simpa using hε1)
    have b := h₂ x.1 K hK 1 (by simpa using hε1)
    have hcY : ((x.1 : ℕ) : ℝ) ^ ε ≤ Y ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hxY hε.le
    have hφ : (0 : ℝ) ≤ (x.1.totient : ℝ)⁻¹ := by positivity
    calc (x.1.totient : ℝ)⁻¹ * (‖nuFac x.1 1‖ * ‖deltaFac x.1 K 1‖)
        ≤ (x.1.totient : ℝ)⁻¹ * ((K₁ * Y ^ ε) * (K₂ * (K : ℝ) ^ ε)) := by
          gcongr
          · exact a.trans (by gcongr)
      _ = _ := by ring
  have hinner : ∀ r ∈ Icc 1 B, ∑ x ∈ allPrim B,
      (if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ ((x.1 * r : ℕ) : ℝ) ≤ Y then ‖kap0 x.1 K‖ else 0) ≤
      if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y then M else 0 := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    by_cases hc : (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y
    · rw [if_pos hc]
      have step1 : ∑ x ∈ allPrim B,
          (if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ ((x.1 * r : ℕ) : ℝ) ≤ Y then ‖kap0 x.1 K‖ else 0) ≤
          ∑ x ∈ allPrim B, (if ((x.1 : ℕ) : ℝ) ≤ Y then
            (x.1.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) else 0) := by
        refine sum_le_sum fun x hx ↦ ?_
        split_ifs with h1 h2
        · exact hone x hx h2
        · exfalso; apply h2
          have := h1.2; push_cast at this
          have hc1 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
          nlinarith
        · positivity
        · exact le_rfl
      refine step1.trans ?_
      unfold allPrim
      rw [sum_sigma]
      have step2 : ∀ j ∈ Icc 1 B, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive),
          (if ((j : ℕ) : ℝ) ≤ Y then (j.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) else 0) ≤
          if ((j : ℕ) : ℝ) ≤ Y then K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε else 0 := by
        intro j hj
        have hj0 : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
        have : NeZero j := ⟨hj0⟩
        rw [sum_const, nsmul_eq_mul]
        split_ifs
        · have hφ : (0 : ℝ) < j.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hj0)
          calc (#((univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)) : ℝ) *
                ((j.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε))
              ≤ (j.totient : ℝ) * ((j.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε)) := by
                gcongr; exact_mod_cast card_prim_le j
            _ = _ := by field_simp
        · simp
      refine (sum_le_sum step2).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, hM]
      gcongr
      have hsub : (Icc 1 B).filter (fun j ↦ ((j : ℕ) : ℝ) ≤ Y) ⊆ Icc 1 ⌊Y⌋₊ := by
        intro j hj
        rw [mem_filter, mem_Icc] at hj
        rw [mem_Icc]
        exact ⟨hj.1.1, Nat.le_floor hj.2⟩
      calc (#((Icc 1 B).filter (fun j ↦ ((j : ℕ) : ℝ) ≤ Y)) : ℝ) ≤ #(Icc 1 ⌊Y⌋₊) := by
            exact_mod_cast card_le_card hsub
        _ ≤ Y := by rw [Nat.card_Icc]; simp only [add_tsub_cancel_right]; exact Nat.floor_le hY0.le
    · rw [if_neg hc]
      refine le_of_eq (sum_eq_zero fun x hx ↦ ?_)
      rw [if_neg]
      intro h
      apply hc
      refine ⟨h.1, ?_⟩
      have := h.2; push_cast at this
      have hc1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast (mem_allPrim.1 hx).1.1
      nlinarith
  refine (sum_le_sum hinner).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hsub : (Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y) ⊆
      (Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ m) := by
    intro r hr
    rw [mem_filter, mem_Icc] at hr
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hr.1.1, Nat.le_floor hr.2.2⟩, hr.2.1⟩
  have hcard := (card_le_card hsub)
  have h3 := hs m ⌊Y⌋₊ hm hY1
  have hfl : ((⌊Y⌋₊ : ℕ) : ℝ) ^ ε ≤ Y ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hY0.le) hε.le
  have hYe : Y ^ (1 + 2 * ε) = Y * Y ^ ε * Y ^ ε := by
    rw [Real.rpow_add hY0, Real.rpow_one, two_mul, Real.rpow_add hY0]; ring
  calc (#((Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y)) : ℝ) * M
      ≤ (Cs * Y ^ ε * (m : ℝ) ^ ε) * M := by
        gcongr
        calc _ ≤ (#((Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ m)) : ℝ) := by
              exact_mod_cast hcard
          _ ≤ Cs * ((⌊Y⌋₊ : ℕ) : ℝ) ^ ε * (m : ℝ) ^ ε := h3
          _ ≤ Cs * Y ^ ε * (m : ℝ) ^ ε := by gcongr
    _ = _ := by rw [hM, hYe]; ring
