-- Prove2me | solution 1 for Young.Hybrid.formK_eq_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:24:49.406043+00:00
-- url     : https://prove2.me/submissions/e8e02db4-c3c6-4867-8c11-606682c4f382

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
import Theorems.hex_cc.hex_b5.Thm_Young_Hybrid_box_prod
import Theorems.hex_98.hex_02.Thm_Young_Hybrid_fSep_ptSep
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The sum `S^{(0)}_{∞,2}` (blueprint, Section 5.5)

The weight `R_Ω(g; m₁, m₂)` is expanded into pieces `(d, r₀, j, i, S, χ)` exactly as the near
pieces of `S_∞`, at `s = 1`, with the conductor weight
`κ_Ω(c) = 1[(c, kg) = 1] 1[4·2^j/(kQ) < r₀c ≤ Y/g] ν_c(1)/φ(c)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid




































end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- An `Ω` piece vanishes when `2M ≤ n₁n₂`: then `m₂ ≥ n₁n₂ ≥ 2M` on the support. -/
theorem solution (w : YWeight) (T N : ℝ) (ℓ : ℕ) {Mk V : ℝ} (hMk : 0 < Mk)
    (hV : 0 < V) {A : ℕ × ℕ → ℂ} {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hA : BoxSupp A n₁ n₂)
    (hM : 2 * Mk ≤ n₁ * n₂) (K : ℕ) (S : Finset ℕ) (s : ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j) :
    formK w T N ℓ Mk V (sepCoeff A K S s) (sepCoeff' A K S s) x = 0 := by
  unfold formK
  refine sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ ?_
  split_ifs
  swap
  · rfl
  by_cases hAu : A u = 0
  · have : sepCoeff A K S s u = 0 := by unfold sepCoeff; split_ifs <;> simp [hAu]
    simp [twist, this]
  by_cases hAv : A v = 0
  · have : sepCoeff' A K S s v = 0 := by unfold sepCoeff'; split_ifs <;> simp [hAv]
    simp [twist, this]
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  have hm2 := (box_prod hn₁.le hn₂.le hA hAv hAu).1
  have hm₁ : (0 : ℝ) < ((u.1 * v.2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hu1 hv2
  have hm₂ : (0 : ℝ) < ((v.1 * u.2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hv1 hu2
  rw [fSep_ptSep omega0 omega0 1 hMk hV hm₁ hm₂]
  have h0 : omega0 (((v.1 * u.2 : ℕ) : ℝ) / Mk) = 0 := by
    refine omega0_eq_zero fun h ↦ ?_
    have h2 := h.2
    rw [div_lt_iff₀ hMk] at h2
    linarith
  rw [h0]; simp
