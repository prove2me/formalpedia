-- Prove2me | solution 1 for Young.Hybrid.smallShift_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:32.624606+00:00
-- url     : https://prove2.me/submissions/c0a4ed07-65a9-48a2-86e9-5663889cbf88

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_81.hex_02.Thm_Young_Hybrid_differentiableAt_deltaFac
import Theorems.hex_3a.hex_0e.Thm_Young_Hybrid_differentiableAt_nuFac
import Theorems.hex_68.hex_c2.Thm_Young_Hybrid_integrable_phiLine
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_66.hex_93.Thm_Young_Hybrid_norm_deltaFac_le
import Theorems.hex_9f.hex_b3.Thm_Young_Hybrid_norm_nuFac_le
import Theorems.hex_27.hex_aa.Thm_Young_Hybrid_one_le_of_mem_moduliW
import Mathlib

/-!
# `S_{≤Y}` = residue term + shifted integral (blueprint, Prop. 5.3)

* `smoothSumSmall_split`: `S_{≤Y} = smallPart (main) + smallPart (shift)`, where `smallPart F`
  is the regrouped sum with `F r c g` in place of the evaluated moduli sum. The main term is
  the residue `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`; the shift term is
  `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`.
* `integrable_phiLine`: `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)` is integrable on `ℝ` for `0 < ε < 1`.
* `smallShift_eq`: the shift term is `(1/2π) ∫ Φ(y) H(y) dy`, where `H(y)` is a finite sum in
  which every factor other than `Φ` is bounded on the line.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

























open Complex in
theorem shiftF_eq (w : YWeight) (Q ε : ℝ) (k r c g : ℕ) :
    shiftF w Q ε k r c g = 1 / (2 * Real.pi) * ∫ y : ℝ, phiLine w ε y * lineB Q ε k r c g y := by
  unfold shiftF
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [phiLine, lineB, zCont]
  ring

open Complex in
theorem integrable_phiLine_mul_lineB (w : YWeight) {Q ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hQ : 0 < Q) (k : ℕ) {r c g : ℕ} (hr : r ≠ 0) (hc : c ≠ 0) (hkg : k * g ≠ 0) :
    Integrable fun y ↦ phiLine w ε y * lineB Q ε k r c g y := by
  obtain ⟨K₁, -, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, -, h₂⟩ := norm_deltaFac_le hε
  have hX : 0 < Q / (r * c) := by positivity
  have hl : Continuous fun y : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
  have hre : ∀ y : ℝ, 0 < ((ε : ℂ) + y * I).re := fun y ↦ by simpa using hε
  refine (integrable_phiLine w hε hε1).mul_bdd (c := (Q / (r * c)) ^ ε * (K₁ * (c : ℝ) ^ ε) *
    (K₂ * ((k * g : ℕ) : ℝ) ^ ε)) ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun y ↦ ?_)
    unfold lineB
    refine ((Continuous.const_cpow hl (Or.inr fun y ↦ ?_)).continuousAt.mul ?_).mul ?_
    · intro h; have := congrArg re h; simp at this; linarith
    · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
        (differentiableAt_nuFac c (hre y)).continuousAt hl.continuousAt
    · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
        (differentiableAt_deltaFac c (k * g) (hre y)).continuousAt hl.continuousAt
  · unfold lineB
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
    have hre' : ((ε : ℂ) + y * I).re = ε := by simp
    have hs : ε ≤ ((ε : ℂ) + y * I).re := hre'.ge
    rw [hre']
    have h1 := h₁ c hc _ hs
    have h2 := h₂ c (k * g) hkg _ hs
    have hK1 : 0 ≤ K₁ * (c : ℝ) ^ ε := (norm_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
      (mul_nonneg (by positivity) hK1)















end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The shifted integral as one `y`-integral**: `smallPart (shift) = (1/2π) ∫ Φ(y) H(y) dy`. -/
theorem solution (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hQ : 0 < Q)
    (hε : 0 < ε) (hε1 : ε < 1) (α : ℕ × ℕ → ℂ) :
    smallPart w Q T N Y k α (shiftF w Q ε k) =
      1 / (2 * Real.pi) * ∫ y : ℝ, phiLine w ε y * shiftH w Q T N Y ε k α y := by
  set f : (Σ j : ℕ, DirichletCharacter ℂ j) → ℕ → ℕ × ℕ → ℕ × ℕ → ℝ → ℂ := fun x r u v y ↦
    phiLine w ε y * ((if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
    else 0) * wHat w T (logRatio u v)) with hf
  have hint : ∀ x ∈ allPrim ⌊2 * Q⌋₊, ∀ r ∈ moduliW Q, ∀ u ∈ pairs N, ∀ v ∈ pairs N, Integrable (f x r u v) := by
    intro x hx r hr u hu v hv
    obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
    obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
    have hc0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
    have hr0 : r ≠ 0 := by have := one_le_of_mem_moduliW hr; omega
    have hkg : k * (u.1 * u.2 * v.1 * v.2) ≠ 0 := by positivity
    simp only [hf]
    split_ifs
    · refine ((integrable_phiLine_mul_lineB w hε hε1 hQ k hr0 hc0 hkg).const_mul
        (((r * k : ℕ) : ℂ) * charPart α x u v * ((x.1 : ℂ) / (x.1.totient : ℂ)) *
          wHat w T (logRatio u v))).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only; ring
    · simp
  have hR : ∫ y : ℝ, phiLine w ε y * shiftH w Q T N Y ε k α y =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N, ∫ y, f x r u v y := by
    have e : (fun y ↦ phiLine w ε y * shiftH w Q T N Y ε k α y) =
        fun y ↦ ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N, f x r u v y := by
      ext y; simp only [shiftH, hf, mul_sum]
    rw [e, integral_finsetSum _ fun x hx ↦ integrable_finsetSum _ fun r hr ↦
      integrable_finsetSum _ fun u hu ↦ integrable_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun u hu ↦
      integrable_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun u hu ↦ integrable_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [integral_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
  rw [hR]
  unfold smallPart
  simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun u _ ↦
    sum_congr rfl fun v _ ↦ ?_
  simp only [hf]
  split_ifs
  · rw [shiftF_eq]
    have e : (fun y ↦ phiLine w ε y * (((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y) *
          wHat w T (logRatio u v))) = fun y ↦ (((r * k : ℕ) : ℂ) * charPart α x u v *
            ((x.1 : ℂ) / (x.1.totient : ℂ)) * wHat w T (logRatio u v)) *
              (phiLine w ε y * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y) := by
      ext y; ring
    rw [e, integral_const_mul]
    ring
  · simp
