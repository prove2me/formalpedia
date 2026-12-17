-- Prove2me | solution 1 for Young.Hybrid.smallPart_main_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:07.700044+00:00
-- url     : https://prove2.me/submissions/4ab7f9d9-2310-4e16-821a-e24471e69e42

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
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_27.hex_aa.Thm_Young_Hybrid_one_le_of_mem_moduliW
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

/-- **`S^{(0)}_{≤Y}` as a pair sum.** -/
theorem solution (w : YWeight) (Q T N Y : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) :
    smallPart w Q T N Y k α (mainF w Q k) =
      ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v := by
  classical
  unfold smallPart aSmall
  conv_lhs => enter [2, x]; rw [sum_comm]; enter [2, u]; rw [sum_comm]
  conv_lhs => rw [sum_comm]; enter [2, u]; rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun x hx ↦
    sum_congr rfl fun r hr ↦ ?_
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_of_mem_moduliW hr; omega)
  have hc0 : (x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_allPrim.1 hx).1.1; omega)
  split_ifs with h
  · unfold mainF kap0 charPart
    have e1 : ((Q / (r * x.1) : ℝ) : ℂ) = (Q : ℂ) * ((r : ℂ) * (x.1 : ℂ))⁻¹ := by
      push_cast; ring
    have e2 : (((r * k : ℕ)) : ℂ) = (r : ℂ) * (k : ℂ) := by push_cast; ring
    have e3 : ((Q * k : ℝ) : ℂ) = (Q : ℂ) * (k : ℂ) := by push_cast; ring
    rw [e1, e2, e3, map_mul]
    generalize (r : ℂ) = R at hr0 ⊢
    generalize (x.1 : ℂ) = C at hc0 ⊢
    generalize ((x.1.totient : ℕ) : ℂ) = P
    have key : R * C * (R * C)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hr0 hc0)
    linear_combination (↑Q * ↑k * P⁻¹ * (α u * (x.2 u.1 * conj (x.2 u.2)) * (conj (α v) *
      conj (x.2 v.1 * conj (x.2 v.2)))) * (mellinW w 1 * (eProd 1 * nuFac x.1 1 *
      deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) 1)) * wHat w T (logRatio u v)) * key
  · simp
