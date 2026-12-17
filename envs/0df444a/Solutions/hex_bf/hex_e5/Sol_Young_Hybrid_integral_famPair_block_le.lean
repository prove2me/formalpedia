-- Prove2me | solution 1 for Young.Hybrid.integral_famPair_block_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:58:45.361252+00:00
-- url     : https://prove2.me/submissions/5f3a8fe6-52e4-47d1-86fb-528d3ecd0560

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
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_8b.hex_bc.Thm_Young_Hybrid_integral_block_le
import Mathlib

/-!
# The separated family bound with the height shift (blueprint, Prop. 5.5 Step 8)

The separation (`SInftySep`) writes the joint weight `f(u, v)` as
`∫ c(z) (u₁/u₂)^{iτ} ψ_σ(u) \bar{(v₁/v₂)^{iτ} ψ'_σ(v)} F(z) dz` with `z = σ + iη`, `τ = cη`.
The factor `(u₁/u₂)^{iτ} \bar{(v₁/v₂)^{iτ}} = e^{iτL(u,v)}` moves the weight `w(|t|/T)` to
`w(|t − τ|/T)` (`wHat_mul_exp`); the unimodular `ψ_σ, ψ'_σ` go into the coefficients. For fixed
`σ`, the `η`-average of the shifted weight is controlled by `lintegral_shifted_le`, which gives the
gain `T/c` against one `Δ`-bound at height `2s`, `s ≥ max(4T, c)` (`norm_family_fsep_le`).
-/

open Finset MeasureTheory Filter
open scoped ComplexConjugate

namespace Young.Hybrid

























end Young.Hybrid



open Finset MeasureTheory Filter
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- Every block `[a, a + s]` of `famPair` is bounded by one `Δ`-bound at height `2s`. -/
theorem solution {R : ℝ} {ℓ : ℕ} {N s D : ℝ} (hs : 0 < s)
    (hY : YoungBound allΘ R ℓ (2 * s) N D) (A A' : ℕ × ℕ → ℂ) (a : ℝ) :
    ∫ t in a..a + s, famPair R ℓ N A A' t ≤
      D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2) / 2 := by
  have h2s : (0 : ℝ) < 2 * s := by positivity
  have hb : ∀ γ : ℕ × ℕ → ℂ, ∫ t in a..a + s, famG allΘ R ℓ N γ t ≤
      D * ∑ u ∈ pairs N, ‖γ u‖ ^ 2 := fun γ ↦ by
    have h := integral_block_le h2s hY γ (a - s)
    rw [intervalIntegral.integral_comp_add_right] at h
    rwa [show 2 * s / 2 + (a - s) = a by ring, show 2 * s + (a - s) = a + s by ring] at h
  unfold famPair
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((continuous_famG _ _ _ _).intervalIntegrable _ _)
    ((continuous_famG _ _ _ _).intervalIntegrable _ _)]
  have := hb A
  have := hb A'
  rw [div_le_div_iff_of_pos_right two_pos]
  linarith
