-- Prove2me | solution 1 for Young.Hybrid.aInf_eq_wGen
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:06.353189+00:00
-- url     : https://prove2.me/submissions/d1051087-7c16-4c4d-b469-152c0d8c4257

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















open scoped Classical in
theorem rMain0_eq (Q : ℝ) (k g d B J m₁ m₂ : ℕ) :
    rMain0 Q k g d B J m₁ m₂ = ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
      if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
        indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) * kap0 x.1 (k * g * (m₁ * m₂)) *
          hJ Q k J (m₁ - m₂) (r₀ * x.1)
      else 0 := by
  unfold rMain0 hJ
  rw [sum_comm]
  refine sum_congr rfl fun r₀ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
    · rw [if_pos ⟨h.1, h.2, hj⟩, if_pos hj]; ring
    · rw [if_neg (fun h' ↦ hj h'.2.2), if_neg hj, mul_zero]
  · refine sum_eq_zero fun j _ ↦ ?_
    rw [if_neg (fun h' ↦ h ⟨h'.1, h'.2.1⟩)]

























end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open ArithmeticFunction in
theorem solution (Q : ℝ) (k B J : ℕ) (x y : ℕ × ℕ) :
    aInf Q k B J x y = wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (fun _ r₀ c ↦ hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
        mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r₀ * c)) := by
  unfold aInf wGen
  refine sum_congr rfl fun d _ ↦ ?_
  rw [rMain0_eq]
