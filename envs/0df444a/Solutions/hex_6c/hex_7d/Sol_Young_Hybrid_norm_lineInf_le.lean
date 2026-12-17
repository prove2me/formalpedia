-- Prove2me | solution 1 for Young.Hybrid.norm_lineInf_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:07:40.842015+00:00
-- url     : https://prove2.me/submissions/725f5c04-4162-4e8a-9641-4cba59518b00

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_66.hex_93.Thm_Young_Hybrid_norm_deltaFac_le
import Theorems.hex_9f.hex_b3.Thm_Young_Hybrid_norm_nuFac_le
import Mathlib

/-!
# The shifted part of `O₊` as one line integral (blueprint, Prop. 5.5, Step 8)

On `s = ε + iy` the shifted integrand of one `(r₀, χ*)` term is `Φ(y) L(y)` with
`Φ(y) = w̃^♯(s) ζ(s) P(s)` (`phiLine (wDual w)`) and the bounded factor
`L(y) = X^{s−1} ν_c(s) δ_{KM}(s)` (`lineInf`). Pulling the finite sums inside, the whole shifted part
of `O₊` is `(1/2π) ∫ Φ(y) H_∞(y) dy` (`shiftTotal_eq`), where `H_∞(y)` is a finite sum. Its bound,
uniform in `y` up to a power of `1 + |y|`, is the content of the remaining steps.
-/

open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid









/-! ### Finite sums through the integral -/













/-! ### The `r`-sum, the `O₊` summand and the total -/



















end Young.Hybrid



open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 < X → ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → ∀ y : ℝ,
      ‖lineInf X ε c d y‖ ≤ X ^ (ε - 1) * K * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le hε
  refine ⟨K₁ * K₂, by positivity, fun X hX c d hc hd y ↦ ?_⟩
  unfold lineInf
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
  have hre : ((ε : ℂ) + y * I - 1).re = ε - 1 := by simp
  have hs : ε ≤ ((ε : ℂ) + y * I).re := by simp
  rw [hre]
  have e1 := h₁ c hc _ hs
  have e2 := h₂ c d hd _ hs
  calc X ^ (ε - 1) * ‖nuFac c (ε + y * I)‖ * ‖deltaFac c d (ε + y * I)‖
      ≤ X ^ (ε - 1) * (K₁ * (c : ℝ) ^ ε) * (K₂ * (d : ℝ) ^ ε) := by gcongr
    _ = X ^ (ε - 1) * (K₁ * K₂) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by ring
