-- Prove2me | solution 1 for Young.Hybrid.hTot_eq_reduced
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:01:44.865149+00:00
-- url     : https://prove2.me/submissions/17a7a0dd-65f0-4c63-9597-f50222b08706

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
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ae.hex_7e.Thm_Young_Hybrid_mOne_liftPair
import Theorems.hex_44.hex_90.Thm_Young_Hybrid_mTwo_liftPair
import Theorems.hex_19.hex_77.Thm_Young_Hybrid_sum_pairs_div_eq
import Mathlib

/-!
# Reduced pairs in the shifted part of `O₊` (blueprint, Prop. 5.5, Step 8)

In the Möbius expansion the pairs satisfy `g₁e₁ ∣ a₁, a₂` and `g₂e₂ ∣ b₁, b₂`. Writing
`x = (g₁u₁, g₂u₂)`, `y = (g₁v₁, g₂v₂)` with reduced pairs `u, v ∈ pairs(N/(g₁g₂))`
(`sum_pairs_div_eq`), the cross terms become `m₁ = u₁v₂`, `m₂ = v₁u₂`, exactly the cross terms of
the pairs `u, v`. The integrand `H_∞` is then a sum of bilinear forms in the reduced coefficients
`A_u = 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] α_{(g₁u₁, g₂u₂)}` (`hTot_eq_reduced`).
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

















theorem hInfF_eq (w : YWeight) (Q T ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) (t : ℝ) :
    hInfF w Q T ε k B J α g₁ g₂ x y t = α x * conj (α y) *
      restInf w Q T ε k B J (g₁ * g₂) (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y) t := by
  unfold hInfF restInf
  split_ifs <;> ring



end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`H_∞` in reduced coordinates**: for each `(g₁, g₂, e₁, e₂)` the `(x, y)`-sum is the bilinear
form `Σ_{u,v ∈ pairs(N/(g₁g₂))} A_u \bar{A_v} R(u₁v₂, v₁u₂)`. -/
theorem solution (w : YWeight) (Q T N ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    hTot w Q T N ε k B J α t =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            restInf w Q T ε k B J (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) t := by
  unfold hTot
  refine sum_congr rfl fun g₁ hg₁ ↦ sum_congr rfl fun g₂ hg₂ ↦ sum_congr rfl fun e₁ _ ↦
    sum_congr rfl fun e₂ _ ↦ ?_
  congr 1
  have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
  have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
  -- the inner `y`-sum, for fixed `x`
  have hy : ∀ x ∈ pairs N, (∑ y ∈ pairs N,
      if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
        hInfF w Q T ε k B J α g₁ g₂ x y t else 0) =
      if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then
        ∑ v ∈ pairs (N / (g₁ * g₂)), (if e₁ ∣ v.1 ∧ e₂ ∣ v.2 ∧ liftPair g₁ g₂ v ∈ pairs N then
          hInfF w Q T ε k B J α g₁ g₂ x (liftPair g₁ g₂ v) t else 0)
      else 0 := by
    intro x _
    split_ifs with hx
    · rw [← sum_pairs_div_eq (e₁ := e₁) (e₂ := e₂) hg₁0 hg₂0
        (fun y ↦ hInfF w Q T ε k B J α g₁ g₂ x y t)]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy' : g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ y.2
      · rw [if_pos ⟨hx.1, hy'.1, hx.2, hy'.2⟩, if_pos hy']
      · rw [if_neg (fun h ↦ hy' ⟨h.2.1, h.2.2.2⟩), if_neg hy']
    · exact sum_eq_zero fun y _ ↦ if_neg fun h ↦ hx ⟨h.1, h.2.2.1⟩
  rw [sum_congr rfl hy, sum_pairs_div_eq (e₁ := e₁) (e₂ := e₂) hg₁0 hg₂0
    (fun x ↦ ∑ v ∈ pairs (N / (g₁ * g₂)), (if e₁ ∣ v.1 ∧ e₂ ∣ v.2 ∧ liftPair g₁ g₂ v ∈ pairs N then
          hInfF w Q T ε k B J α g₁ g₂ x (liftPair g₁ g₂ v) t else 0))]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold redCoeff
  split_ifs with hu
  · refine sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [hInfF_eq, mOne_liftPair hg₁0 hg₂0, mTwo_liftPair hg₁0 hg₂0]
    · simp
  · simp
