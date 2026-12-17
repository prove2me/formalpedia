-- Prove2me | solution 1 for Young.Hybrid.logRatio_eq_mOne_mTwo
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:45.411163+00:00
-- url     : https://prove2.me/submissions/1c642fa2-b30e-4cd9-bddf-ec9e7156a084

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
import Theorems.hex_9d.hex_2a.Thm_Young_Hybrid_crossGcd_eq
import Theorems.hex_d3.hex_f9.Thm_Young_Hybrid_cross_div_eq
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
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
























end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem solution {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    Real.log (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) -
      Real.log (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) = logRatio x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  have hg : 0 < crossGcd x y := by rw [crossGcd_eq hx hy]; positivity
  have hd1 : crossGcd x y ∣ x.1 * y.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd2 : crossGcd x y ∣ y.1 * x.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [← h1, ← h2, Nat.cast_div hd1 (by positivity), Nat.cast_div hd2 (by positivity)]
  unfold logRatio
  have p1 : (0 : ℝ) < ((x.1 * y.2 : ℕ) : ℝ) := by positivity
  have p2 : (0 : ℝ) < ((y.1 * x.2 : ℕ) : ℝ) := by positivity
  rw [Real.log_div p1.ne' (by positivity), Real.log_div p2.ne' (by positivity)]
  ring
