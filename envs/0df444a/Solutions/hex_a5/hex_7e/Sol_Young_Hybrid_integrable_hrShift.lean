-- Prove2me | solution 1 for Young.Hybrid.integrable_hrShift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:33.139488+00:00
-- url     : https://prove2.me/submissions/409392b3-b763-40f3-8030-653801f2dd2f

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
import Theorems.hex_81.hex_02.Thm_Young_Hybrid_differentiableAt_deltaFac
import Theorems.hex_3a.hex_0e.Thm_Young_Hybrid_differentiableAt_nuFac
import Theorems.hex_68.hex_c2.Thm_Young_Hybrid_integrable_phiLine
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_6c.hex_7d.Thm_Young_Hybrid_norm_lineInf_le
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





theorem continuous_lineInf {ε : ℝ} (hε : 0 < ε) {X : ℝ} (hX : 0 < X) (c d : ℕ) :
    Continuous (lineInf X ε c d) := by
  have hl : Continuous fun y : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
  have hre : ∀ y : ℝ, 0 < ((ε : ℂ) + y * I).re := fun y ↦ by simpa using hε
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  unfold lineInf
  refine ((Continuous.const_cpow (hl.sub continuous_const) (Or.inl ?_)).continuousAt.mul ?_).mul ?_
  · exact_mod_cast hX.ne'
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_nuFac c (hre y)).continuousAt hl.continuousAt
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_deltaFac c d (hre y)).continuousAt hl.continuousAt

theorem integrable_phiLine_mul_lineInf (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {X : ℝ} (hX : 0 < X) {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Integrable fun y ↦ phiLine (wDual w) ε y * lineInf X ε c d y := by
  obtain ⟨K, -, hK⟩ := norm_lineInf_le hε
  exact (integrable_phiLine (wDual w) hε hε1).mul_bdd
    (continuous_lineInf hε hX c d).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hK X hX c d hc hd y)

/-! ### Finite sums through the integral -/

theorem integrable_mul_sum {ι : Type*} (Φ : ℝ → ℂ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Integrable fun t ↦ Φ t * f i t) :
    Integrable fun t ↦ Φ t * ∑ i ∈ s, f i t := by
  simp_rw [mul_sum]
  exact integrable_finsetSum s h



theorem integrable_mul_const_mul (Φ f : ℝ → ℂ) (a : ℂ) (h : Integrable fun t ↦ Φ t * f t) :
    Integrable fun t ↦ Φ t * (a * f t) := by
  have := h.const_mul a
  refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only; ring



theorem integrable_mul_ite (Φ f : ℝ → ℂ) (P : Prop) [Decidable P]
    (h : P → Integrable fun t ↦ Φ t * f t) :
    Integrable fun t ↦ Φ t * (if P then f t else 0) := by
  split_ifs with hP
  · exact h hP
  · simp



/-! ### The `r`-sum, the `O₊` summand and the total -/



















end Young.Hybrid



open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
theorem solution (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k g d B J m₁ m₂ : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂) :
    Integrable fun y ↦ phiLine (wDual w) ε y * hrShift Q ε k g d B J m₁ m₂ y := by
  unfold hrShift
  refine integrable_mul_sum _ _ _ fun j _ ↦ integrable_mul_sum _ _ _ fun r₀ hr₀ ↦
    integrable_mul_sum _ _ _ fun x hx ↦ integrable_mul_ite _ _ _ fun _ ↦ ?_
  refine integrable_mul_const_mul _ _ _ ?_
  have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
  have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
  have hD : (0 : ℝ) < ((m₁ - m₂ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
  have hx' : (0 : ℝ) < x.1 := by exact_mod_cast Nat.pos_of_ne_zero hx0
  exact integrable_phiLine_mul_lineInf w hε hε1 (by positivity) hx0
    (mul_ne_zero (mul_ne_zero hk hg) (mul_ne_zero (by omega) (by omega)))
