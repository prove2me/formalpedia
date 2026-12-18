-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AllExponents.complex_isLeast
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:50:37.890698+00:00
-- url     : https://prove2.me/submissions/9853315a-5416-4a23-8393-b7fab34882ef

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval
import Theorems.hex_7f.hex_e6.Thm_HlawkaSchatten_DiagonalConstruction_campaign_cutoff2
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_9e.hex_0c.Thm_HlawkaSchatten_LpThreshold_hlawka_holds_below

set_option autoImplicit false

/-
The sharp complex coordinate Hlawka constant for every real exponent p ≥ 1.
Copyright (c) 2026 Ezzeri Esa. Released under Apache 2.0.
Helpers are private to this solution. The only public mathematical declaration is the final theorem.
The three Theorems imports name actual public records; local matching stubs are excluded from the payload.
-/

section


namespace HlawkaDiagonal_v1.PGeOne.DiagonalConstruction
end HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

end

section



end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! Relate Route T's zero-sum quartet to the published mission predicate.
The first two dimensions also admit direct proofs. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open HlawkaDiagonal_v1.PGeOne HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

private theorem hasHlawkaConstant_one_iff {E : Type*} [Add E] (N : E → ℝ) :
    HasHlawkaConstant N 1 ↔ ∀ x y z, N (x+y) + N (x+z) + N (y+z) ≤
      N x + N y + N z + N (x+y+z) := by
  unfold HasHlawkaConstant tripleGap pairGapSum pairGap
  constructor <;> intro h x y z <;> specialize h x y z <;> linarith

/-- The final specialization of the quartet theorem works in every additive commutative group. -/
private theorem hasHlawkaConstant_one_of_zeroSum {E : Type*} [AddCommGroup E] (N : E → ℝ)
    (hneg : ∀ x, N (-x) = N x)
    (hq : ∀ f : Fin 4 → E, (∑ i, f i) = 0 →
      N (f 0 + f 3) + N (f 0 + f 2) + N (f 0 + f 1) ≤ ∑ i, N (f i)) :
    HasHlawkaConstant N 1 := by
  apply (hasHlawkaConstant_one_iff N).2
  intro x y z
  have hz : (∑ i : Fin 4, ![x, y, z, -(x+y+z)] i) = 0 := by
    simp [Fin.sum_univ_succ]
  have hs := hq _ hz
  have hpair : x + -(x+y+z) = -(y+z) := by abel
  simp [Fin.sum_univ_succ, -neg_add_rev, hpair, hneg] at hs
  linarith

/-- The scalar Hlawka inequality, using each possible sign of the three pair sums. -/
private theorem real_abs_hlawka (x y z : ℝ) :
    |x+y| + |x+z| + |y+z| ≤ |x| + |y| + |z| + |x+y+z| := by
  rcases abs_choice (x+y) with h₁ | h₁ <;>
    rcases abs_choice (x+z) with h₂ | h₂ <;>
    rcases abs_choice (y+z) with h₃ | h₃ <;>
    linarith only [h₁, h₂, h₃, le_abs_self x, neg_le_abs x, le_abs_self y, neg_le_abs y,
      le_abs_self z, neg_le_abs z, le_abs_self (x+y+z), neg_le_abs (x+y+z)]

private theorem lpNorm_fin_one {p : ℝ} (hp : 0 < p) (x : Fin 1 → ℝ) : lpNorm p x = |x 0| := by
  simp only [lpNorm, Fin.sum_univ_one, Real.norm_eq_abs]
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem hlawka_fin_one {p : ℝ} (hp : 0 < p) :
    HasHlawkaConstant (lpNorm p : (Fin 1 → ℝ) → ℝ) 1 := by
  apply (hasHlawkaConstant_one_iff _).2
  intro x y z
  simpa only [lpNorm_fin_one hp, Pi.add_apply] using real_abs_hlawka (x 0) (y 0) (z 0)

private theorem hlawka_fin_zero (p : ℝ) :
    HasHlawkaConstant (lpNorm p : (Fin 0 → ℝ) → ℝ) 1 := by
  apply (hasHlawkaConstant_one_iff _).2
  intro x y z
  simp only [lpNorm, Finset.univ_eq_empty, Finset.sum_empty]
  have hz : 0 ≤ (0 : ℝ) ^ (1 / p) := Real.rpow_nonneg (by norm_num) _
  linarith

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! The averaging step of exponent transfer. The moment representation used here
is constructed in StableLaw. The published mission definitions are used throughout. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.mathlibStandardSet true



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open HlawkaDiagonal_v1.PGeOne HlawkaDiagonal_v1.PGeOne.DiagonalConstruction MeasureTheory

/-- A positive mean of pullbacks by additive maps preserves constant-one Hlawka. -/
private theorem hlawka_of_mean {E F Ω : Type*} [AddCommGroup E] [AddCommGroup F] [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → E →+ F) (N : F → ℝ) (M : E → ℝ) {c : ℝ} (hc : 0 < c)
    (hN : HasHlawkaConstant N 1)
    (hi : ∀ v, Integrable (fun w => N (D w v)) μ)
    (hmean : ∀ v, (∫ w, N (D w v) ∂μ) = c * M v) :
    HasHlawkaConstant M 1 := by
  apply (hasHlawkaConstant_one_iff M).2
  intro x y z
  have hwise (w : Ω) :
      N (D w (x+y)) + N (D w (x+z)) + N (D w (y+z)) ≤
        N (D w x) + N (D w y) + N (D w z) + N (D w (x+y+z)) := by
    simpa only [map_add] using (hasHlawkaConstant_one_iff N).1 hN (D w x) (D w y) (D w z)
  have hInt := integral_mono (((hi (x+y)).add (hi (x+z))).add (hi (y+z)))
    ((((hi x).add (hi y)).add (hi z)).add (hi (x+y+z))) hwise
  change (∫ w, N (D w (x+y)) + N (D w (x+z)) + N (D w (y+z)) ∂μ) ≤
    (∫ w, N (D w x) + N (D w y) + N (D w z) + N (D w (x+y+z)) ∂μ) at hInt
  have i₂ (a b : E) : Integrable (fun w => N (D w a) + N (D w b)) μ := (hi a).add (hi b)
  have i₃ (a b d : E) : Integrable (fun w => N (D w a) + N (D w b) + N (D w d)) μ :=
    (i₂ a b).add (hi d)
  rw [integral_add (i₂ (x+y) (x+z)) (hi (y+z)),
    integral_add (hi (x+y)) (hi (x+z)),
    integral_add (i₃ x y z) (hi (x+y+z)),
    integral_add (i₂ x y) (hi z), integral_add (hi x) (hi y)] at hInt
  apply (mul_le_mul_iff_right₀ hc).mp
  simpa only [hmean, mul_add] using hInt

private def diagonalScale {n : ℕ} (w : Fin n → ℝ) : (Fin n → ℝ) →+ (Fin n → ℝ) where
  toFun x i := w i * x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

/-- A positive multiple of the smaller-exponent norm equals the integral of larger-exponent
norms over diagonal scalings. -/
private def HasDiagonalMean (r p : ℝ) (n : ℕ) : Prop :=
  ∃ μ : Measure (Fin n → ℝ), ∃ c : ℝ, 0 < c ∧
    (∀ x, Integrable (fun w => lpNorm p (diagonalScale w x)) μ) ∧
    ∀ x, (∫ w, lpNorm p (diagonalScale w x) ∂μ) = c * lpNorm r x

private theorem hlawka_of_diagonalMean {p r : ℝ} {n : ℕ} (hm : HasDiagonalMean r p n)
    (hp : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1) :
    HasHlawkaConstant (lpNorm r : (Fin n → ℝ) → ℝ) 1 := by
  obtain ⟨μ, c, hc, hi, hmean⟩ := hm
  exact hlawka_of_mean μ diagonalScale _ _ hc hp hi hmean

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! Integrability and scaling of the real kernel used to recover fractional
moments from the positive stable Laplace transform. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open Set MeasureTheory

private noncomputable def fractionalMomentKernel (α β t : ℝ) : ℝ :=
  (1 - Real.exp (-(t ^ α))) * t ^ (-β - 1)

private theorem fractionalMomentKernel_pos (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < fractionalMomentKernel α β t := by
  unfold fractionalMomentKernel
  exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos ht _))))
    (Real.rpow_pos_of_pos ht _)

private theorem integrable_fractionalMomentKernel {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    IntegrableOn (fractionalMomentKernel α β) (Ioi 0) := by
  have hmeas : Measurable (fractionalMomentKernel α β) := by unfold fractionalMomentKernel; fun_prop
  have hnear : IntegrableOn (fractionalMomentKernel α β) (Ioo 0 1) := by
    apply ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).2
      (show -1 < α + (-β-1) by linarith)).mono' hmeas.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    rw [Real.norm_eq_abs, abs_of_pos (fractionalMomentKernel_pos _ _ ht.1),
      Real.rpow_add ht.1]
    unfold fractionalMomentKernel
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.1.le _)
    linarith [Real.add_one_le_exp (-(t ^ α))]
  have hfar : IntegrableOn (fractionalMomentKernel α β) (Ici 1) := by
    apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    apply (integrableOn_Ioi_rpow_of_lt (show -β-1 < -1 by linarith) zero_lt_one).mono'
      hmeas.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_pos (fractionalMomentKernel_pos _ _ ht₀)]
    unfold fractionalMomentKernel
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht₀.le _) (by linarith [Real.exp_pos (-(t^α))])
  exact (hnear.union hfar).mono_set (by intro t ht; exact lt_or_ge t 1 |>.imp (fun h => ⟨ht,h⟩) id)

private theorem integral_fractionalMomentKernel_pos {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < ∫ t in Ioi 0, fractionalMomentKernel α β t := by
  have hp (t : ℝ) (ht : t ∈ Ioi 0) := fractionalMomentKernel_pos α β ht
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hp t ht).le)
    (integrable_fractionalMomentKernel hβ hβα)]
  have hs : Function.support (fractionalMomentKernel α β) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun t ht => (hp t ht).ne')
  rw [hs]
  simp

private theorem integral_scaled_fractionalMomentKernel {α β b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi 0, (1 - Real.exp (-((b * t)^α))) * t^(-β-1)) =
      b^β * ∫ t in Ioi 0, fractionalMomentKernel α β t := by
  have hscale {t : ℝ} (ht : 0 < t) :
      (1 - Real.exp (-((b*t)^α))) * t^(-β-1) =
      b^(β+1) * fractionalMomentKernel α β (b*t) := by
    unfold fractionalMomentKernel
    rw [show -β-1 = -(β+1) by ring]
    simp only [Real.mul_rpow hb.le ht.le, Real.rpow_neg hb.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hb (β+1))]
  calc
    _ = ∫ t in Ioi 0, b^(β+1) * fractionalMomentKernel α β (b*t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => hscale ht)
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 hb, mul_zero,
        smul_eq_mul, Real.rpow_add hb, Real.rpow_one]
      field_simp

private noncomputable def fractionalMomentConstant (α β : ℝ) : ℝ :=
  ∫ t in Ioi 0, fractionalMomentKernel α β t

private theorem scaled_kernel_integral {α β b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 ≤ b) :
    (∫ t in Ioi 0, (1 - Real.exp (-((b*t)^α))) * t^(-β-1)) =
      b^β * fractionalMomentConstant α β := by
  rcases hb.eq_or_lt with h | h
  · subst b
    simp [Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne']
  · exact integral_scaled_fractionalMomentKernel h

/-- A nonnegative variable with the indicated Laplace transform has a finite
fractional moment, with a scale-independent positive normalization. -/
private theorem fractionalMoment_of_laplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {α β b : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hβα : β < α)
    (hb : 0 ≤ b) (f : Ω → ℝ) (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y)
    (hl : ∀ t : ℝ, 0 < t → (∫ y, Real.exp (-t*f y) ∂μ) = Real.exp (-((b*t)^α))) :
    Integrable (fun y => f y ^ β) μ ∧
    (∫ y, f y ^ β ∂μ) = b^β * (fractionalMomentConstant α β / fractionalMomentConstant 1 β) := by
  let K (t : ℝ) (y : Ω) := (1 - Real.exp (-t * f y)) * t ^ (-β-1)
  let G (t : ℝ) := (1 - Real.exp (-((b*t)^α))) * t ^ (-β-1)
  have hα := hβ.trans hβα
  have hC : 0 < fractionalMomentConstant 1 β := integral_fractionalMomentKernel_pos hβ hβ₁
  have hG : (∫ t in Ioi 0, G t) = b^β * fractionalMomentConstant α β :=
    scaled_kernel_integral hα hβ hb
  have hGi : IntegrableOn G (Ioi 0) := by
    rcases hb.eq_or_lt with h | h
    · subst b
      simp [G, Real.zero_rpow hα.ne']
    · by_contra H
      rw [integral_undef H] at hG
      exact (mul_pos (Real.rpow_pos_of_pos h β) (integral_fractionalMomentKernel_pos hβ hβα)).ne hG
  have hKm : Measurable (Function.uncurry K) := by unfold K Function.uncurry; fun_prop
  have hexp (t : ℝ) (ht : 0 < t) : Integrable (fun y => Real.exp (-t*f y)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf₀ y))
  have hKi (t : ℝ) (ht : 0 < t) : Integrable (K t) μ :=
    ((integrable_const (1:ℝ)).sub (hexp t ht)).mul_const _
  have hint (t : ℝ) (ht : 0 < t) : (∫ y, K t y ∂μ) = G t := by
    unfold K G
    rw [integral_mul_const, integral_sub (integrable_const _) (hexp t ht), integral_const, hl t ht]
    simp
  have hprod : Integrable (Function.uncurry K) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff hKm.aestronglyMeasurable).2
      ⟨ae_restrict_of_forall_mem measurableSet_Ioi hKi, hGi.congr ?_⟩
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change G t = ∫ y, ‖K t y‖ ∂μ
    rw [← hint t ht]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      have hn : 0 ≤ K t y := mul_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hf₀ y))))
        (Real.rpow_nonneg ht.le _)
      simp [Real.norm_eq_abs, abs_of_nonneg hn]
  have hfint (y : Ω) : (∫ t in Ioi 0, K t y) = f y ^ β * fractionalMomentConstant 1 β := by
    simpa only [K, Real.rpow_one, neg_mul, mul_comm (f y)] using
      (scaled_kernel_integral (α := 1) zero_lt_one hβ (hf₀ y))
  have hfi := hprod.integral_prod_right
  change Integrable (fun y => ∫ t in Ioi 0, K t y) μ at hfi
  simp_rw [hfint] at hfi
  constructor
  · simpa only [mul_assoc, mul_inv_cancel₀ hC.ne', mul_one] using hfi.mul_const (fractionalMomentConstant 1 β)⁻¹
  · have he := integral_integral_swap hprod
    change (∫ t in Ioi 0, ∫ y, K t y ∂μ) = ∫ y, (∫ t in Ioi 0, K t y) ∂μ at he
    simp_rw [hfint] at he
    rw [setIntegral_congr_fun measurableSet_Ioi hint, hG, integral_mul_const] at he
    rw [← mul_div_assoc]
    exact (eq_div_iff hC.ne').2 he.symm

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# Positive stable moments and diagonal means

Independence gives the Laplace transform of a weighted sum of positive stable variables.
Its fractional moment then represents the smaller-exponent norm as a positive multiple
of the mean of diagonally rescaled larger-exponent norms.
-/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open MeasureTheory HlawkaDiagonal_v1.PGeOne.DiagonalConstruction
open scoped NNReal

/-- A one-dimensional Laplace identity fixes the transform of every nonnegative weighted sum. -/
private theorem laplace_weighted_sum {ι : Type*} [Fintype ι] (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (α : ℝ) (hμ : ∀ u : ℝ, 0 ≤ u →
      (∫ y : ℝ≥0, Real.exp (-u*y) ∂μ) = Real.exp (-(u^α)))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y : ι → ℝ≥0, Real.exp (-t * ∑ i, a i * y i) ∂(Measure.pi fun _ => μ)) =
      Real.exp (-(t^α) * ∑ i, (a i)^α) := by
  have factor (y : ι → ℝ≥0) :
      Real.exp (-t * ∑ i, a i * y i) = ∏ i, Real.exp (-(t*a i) * y i) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [factor]
  rw [integral_fintype_prod_eq_prod (fun i (u : ℝ≥0) => Real.exp (-(t*a i) * u))]
  simp_rw [hμ _ (mul_nonneg ht (ha _)), Real.mul_rpow ht (ha _)]
  rw [← Real.exp_sum, Finset.mul_sum]
  simp [neg_mul]

private noncomputable def stableWeights {n : ℕ} (p : ℝ) (y : Fin n → ℝ≥0) : Fin n → ℝ :=
  fun i => (y i : ℝ)^(1/p)

private theorem lpNorm_stableWeights {p : ℝ} (hp : 0 < p) {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℝ≥0) :
    lpNorm p (diagonalScale (stableWeights p y) x) = (∑ i, |x i|^p * y i)^(1/p) := by
  unfold HlawkaSchatten.DiagonalConstruction.lpNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖(y i : ℝ)^(1/p) * x i‖ ^ p = _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (y i).coe_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg (y i).coe_nonneg _) (abs_nonneg _),
    ← Real.rpow_mul (y i).coe_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one, mul_comm]

/-- Push the weighted-moment measure forward to a measure on real diagonal scalings. -/
private theorem diagonalMean_of_weighted_moments {r p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {n : ℕ} (μ : Measure (Fin n → ℝ≥0))
    (hi : ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) →
      Integrable (fun y : Fin n → ℝ≥0 => (∑ i, a i * y i)^(1/p)) μ)
    (hm : ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) →
      (∫ y : Fin n → ℝ≥0, (∑ i, a i * y i)^(1/p) ∂μ) = c * (∑ i, (a i)^(r/p))^(1/r)) :
    HasDiagonalMean r p n := by
  have hW : Measurable (stableWeights (n := n) p) := by unfold stableWeights; fun_prop
  have hN (x : Fin n → ℝ) : Continuous (fun w : Fin n → ℝ => lpNorm p (diagonalScale w x)) := by
    unfold HlawkaSchatten.DiagonalConstruction.lpNorm
    change Continuous (fun w : Fin n → ℝ => (∑ i, ‖w i * x i‖^p)^(1/p))
    fun_prop (disch := positivity)
  refine ⟨μ.map (stableWeights p), c, hc, ?_, ?_⟩
  · intro x
    apply (integrable_map_measure (hN x).aestronglyMeasurable hW.aemeasurable).2
    simpa only [Function.comp_def, lpNorm_stableWeights hp] using
      hi (fun i => |x i|^p) (fun i => Real.rpow_nonneg (abs_nonneg _) _)
  · intro x
    rw [integral_map hW.aemeasurable (hN x).aestronglyMeasurable]
    simp_rw [lpNorm_stableWeights hp]
    rw [hm _ (fun i => Real.rpow_nonneg (abs_nonneg _) _)]
    simp only [HlawkaSchatten.DiagonalConstruction.lpNorm, Real.norm_eq_abs,
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ r hp.ne']

/-- The one-dimensional positive stable probability law specified by its Laplace transform. -/
private def HasPositiveStable (α : ℝ) : Prop :=
  ∃ μ : Measure ℝ≥0, IsProbabilityMeasure μ ∧ ∀ t : ℝ, 0 ≤ t →
    (∫ y : ℝ≥0, Real.exp (-t*y) ∂μ) = Real.exp (-(t^α))

/-- A positive stable law of index `r / p` gives the diagonal mean in every finite dimension. -/
private theorem diagonalMean_of_positiveStable {r p : ℝ} (hr : 1 < r) (hrp : r < p)
    (hs : HasPositiveStable (r/p)) (n : ℕ) : HasDiagonalMean r p n := by
  obtain ⟨μ, hprob, hl⟩ := hs
  have hr₀ : 0 < r := by linarith
  have hp : 0 < p := hr₀.trans hrp
  have hα : 0 < r/p := div_pos hr₀ hp
  have hβ : 0 < 1/p := one_div_pos.mpr hp
  have hβ₁ : 1/p < 1 := (div_lt_one hp).2 (hr.trans hrp)
  have hβα : 1/p < r/p := (div_lt_div_iff_of_pos_right hp).2 hr
  let c := fractionalMomentConstant (r/p) (1/p) / fractionalMomentConstant 1 (1/p)
  have hc : 0 < c := div_pos (integral_fractionalMomentKernel_pos hβ hβα)
    (integral_fractionalMomentKernel_pos hβ hβ₁)
  let ν : Measure (Fin n → ℝ≥0) := Measure.pi fun _ => μ
  have hm (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
      Integrable (fun y : Fin n → ℝ≥0 => (∑ i, a i * y i)^(1/p)) ν ∧
      (∫ y : Fin n → ℝ≥0, (∑ i, a i * y i)^(1/p) ∂ν) = c * (∑ i, (a i)^(r/p))^(1/r) := by
    let A := ∑ i, (a i)^(r/p)
    have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (ha i) _)
    let b := A ^ (1/(r/p))
    have hb : 0 ≤ b := Real.rpow_nonneg hA _
    have hbα : b ^ (r/p) = A := by
      rw [show b = A ^ (1/(r/p)) from rfl, ← Real.rpow_mul hA, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hf (y : Fin n → ℝ≥0) : 0 ≤ ∑ i, a i * y i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (y i).coe_nonneg
    obtain ⟨hi, he⟩ := fractionalMoment_of_laplace ν hβ hβ₁ hβα hb
      (fun y : Fin n → ℝ≥0 => ∑ i, a i * y i) (by fun_prop) hf (fun t ht => by
        rw [laplace_weighted_sum μ (r/p) hl a ha ht.le, Real.mul_rpow hb ht.le, hbα]
        congr 1
        dsimp [A]
        ring)
    refine ⟨hi, ?_⟩
    have hpow : 1 / (r/p) * (1/p) = 1/r := by field_simp
    change (∫ y : Fin n → ℝ≥0, (∑ i, a i * y i)^(1/p) ∂ν) = b^(1/p) * c at he
    simp only [b, ← Real.rpow_mul hA, hpow] at he
    exact he.trans (mul_comm _ _)
  exact diagonalMean_of_weighted_moments hp hc ν (fun a ha => (hm a ha).1) (fun a ha => (hm a ha).2)

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! A triangular array of finite Pareto sums. The lower cutoff is chosen so
that the first-order Laplace deficit of n samples converges to t^α. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open ProbabilityTheory MeasureTheory Real Set Filter
open scoped NNReal ENNReal Topology

private noncomputable def jumpKernel (α t x : ℝ) :=
  (1 - Real.exp (-t*x)) * x^(-α-1)

private theorem pareto_laplace_deficit {a α t : ℝ} (ha : 0 < a) (hα : 0 < α) (ht : 0 ≤ t) :
    1 - (∫ x : ℝ, Real.exp (-t * (x.toNNReal : ℝ)) ∂(paretoMeasure a α)) =
      (α*a^α) * ∫ x in Ioi a, jumpKernel α t x := by
  have : IsProbabilityMeasure (paretoMeasure a α) := isProbabilityMeasure_paretoMeasure ha hα
  have hi : Integrable (fun x : ℝ => Real.exp (-t * (x.toNNReal : ℝ))) (paretoMeasure a α) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) x.toNNReal.coe_nonneg)
  calc
    _ = ∫ x : ℝ, 1 - Real.exp (-t * (x.toNNReal : ℝ)) ∂(paretoMeasure a α) := by
      rw [integral_sub (integrable_const _) hi, integral_const]; simp
    _ = ∫ x : ℝ, (Ici a).indicator (fun u => (α*a^α) * jumpKernel α t u) x := by
      have hm : Measurable (paretoPDF a α) := by unfold paretoPDF; fun_prop
      rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul hm
        (.of_forall (fun x => (show paretoPDF a α x < ∞ from ENNReal.ofReal_lt_top)))]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change (ENNReal.ofReal (paretoPDFReal a α x)).toReal * (1-Real.exp (-t*(x.toNNReal:ℝ))) = _
      rw [ENNReal.toReal_ofReal (paretoPDFReal_nonneg ha.le hα.le _)]
      by_cases hx : a ≤ x
      · rw [indicator_of_mem (show x ∈ Ici a from hx), paretoPDFReal, if_pos hx, Real.coe_toNNReal _ (ha.le.trans hx)]
        simp only [jumpKernel, neg_add, sub_eq_add_neg]
        ring
      · simp [paretoPDFReal, hx]
    _ = _ := by rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]

private noncomputable def paretoCutoff (α C : ℝ) (n : ℕ) : ℝ :=
  ((1 / ((n:ℝ)+1)) / (α*C))^(1/α)

private theorem cutoff_props {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    (∀ n, 0 < paretoCutoff α C n) ∧ Antitone (paretoCutoff α C) ∧
    Tendsto (paretoCutoff α C) atTop (𝓝 0) := by
  have hpow : 0 < 1/α := one_div_pos.mpr hα
  refine ⟨fun n => by unfold paretoCutoff; positivity, ?_, ?_⟩
  · intro n m hnm
    apply Real.rpow_le_rpow (by positivity) _ hpow.le
    apply div_le_div_of_nonneg_right _ (mul_pos hα hC).le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  · have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (α*C)
    rw [zero_div] at hbase
    change Tendsto (fun n : ℕ => ((1 / ((n:ℝ)+1)) / (α*C))^(1/α)) atTop (𝓝 0)
    simpa only [Function.comp_def, Real.zero_rpow hpow.ne'] using
      ((Real.continuous_rpow_const hpow.le).tendsto 0).comp hbase

private theorem cutoff_integral_tendsto {α C t : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (ht : 0 < t) :
    Tendsto (fun n => ∫ x in Ioi (paretoCutoff α C n), jumpKernel α t x) atTop
      (𝓝 (t^α * fractionalMomentConstant 1 α)) := by
  obtain ⟨hpos, hanti, hto⟩ := cutoff_props hα hC
  have hs : (⋃ n : ℕ, Ioi (paretoCutoff α C n)) = Ioi 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (hpos n).trans hn
    · intro hx
      obtain ⟨n, hn⟩ := (hto.eventually_lt_const hx).exists
      exact mem_iUnion.mpr ⟨n, hn⟩
  have he : (∫ x in Ioi 0, jumpKernel α t x) = t^α * fractionalMomentConstant 1 α := by
    simpa [jumpKernel, fractionalMomentConstant, Real.rpow_one, neg_mul] using
      (integral_scaled_fractionalMomentKernel (α := 1) (β := α) ht)
  have hi : IntegrableOn (jumpKernel α t) (Ioi 0) := by
    by_contra hh
    exact (mul_pos (Real.rpow_pos_of_pos ht α) (integral_fractionalMomentKernel_pos hα hα₁)).ne
      ((integral_undef hh).symm.trans he)
  rw [← he, ← hs] at *
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi (hanti h)) hi

private noncomputable def compactSum {n : ℕ} (y : Fin n → ℝ) : unitInterval :=
  ⟨Real.exp (-(∑ i, ((y i).toNNReal : ℝ))), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => (y i).toNNReal.coe_nonneg))⟩

private theorem compactSum_measurable (n : ℕ) : Measurable (@compactSum n) := by
  apply Measurable.subtype_mk
  fun_prop

private theorem compactSum_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : unitInterval, (x:ℝ)^t ∂((Measure.pi (fun _ : Fin n => μ)).map compactSum)) =
      (∫ x : ℝ, Real.exp (-t * (x.toNNReal : ℝ)) ∂μ)^n := by
  have hm : Measurable (fun x : unitInterval => (x:ℝ)^t) :=
    ((Real.continuous_rpow_const ht).comp continuous_subtype_val).measurable
  rw [integral_map (compactSum_measurable n).aemeasurable hm.aestronglyMeasurable]
  have h (y : Fin n → ℝ) : (compactSum y : ℝ)^t = ∏ i, Real.exp (-t * ((y i).toNNReal : ℝ)) := by
    change (Real.exp (-(∑ i, ((y i).toNNReal : ℝ))))^t = _
    rw [← Real.exp_mul, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun _ (x : ℝ) => Real.exp (-t * (x.toNNReal : ℝ)))]
  simp

/-- Probability measures on [0,1] with moments converging to the desired Laplace transform. -/
private theorem exists_pareto_approximants {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ ν : ℕ → ProbabilityMeasure unitInterval, ∀ t : ℝ, 0 < t →
      Tendsto (fun n => ∫ x, (x : ℝ)^t ∂(ν n : Measure unitInterval)) atTop (𝓝 (Real.exp (-(t^α)))) := by
  let C := fractionalMomentConstant 1 α
  have hC : 0 < C := integral_fractionalMomentKernel_pos hα hα₁
  let a := paretoCutoff α C
  have ha : ∀ n, 0 < a n := (cutoff_props hα hC).1
  let μ (n : ℕ) := paretoMeasure (a n) α
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := isProbabilityMeasure_paretoMeasure (ha n) hα
  let ν (n : ℕ) : ProbabilityMeasure unitInterval :=
    ⟨(Measure.pi (fun _ : Fin n => μ n)).map compactSum,
      Measure.isProbabilityMeasure_map (compactSum_measurable n).aemeasurable⟩
  refine ⟨ν, fun t ht => ?_⟩
  let J (n : ℕ) := ∫ x in Ioi (a n), jumpKernel α t x
  let g (n : ℕ) := - (J n / C) / ((n:ℝ)+1)
  have hJ : Tendsto J atTop (𝓝 (t^α*C)) := cutoff_integral_tendsto hα hα₁ hC ht
  have hscale (n : ℕ) : α * (a n)^α = 1 / (((n:ℝ)+1)*C) := by
    change α * (((1 / ((n:ℝ)+1)) / (α*C))^(1/α))^α = _
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    field_simp
  have hg : Tendsto (fun n : ℕ => (n:ℝ)*g n) atTop (𝓝 (-(t^α))) := by
    have hL := (tendsto_natCast_div_add_atTop (1:ℝ)).mul ((hJ.div_const C).neg)
    have hlim : (1:ℝ) * (-(t^α*C / C)) = -(t^α) := by field_simp
    rw [hlim] at hL
    exact hL.congr (fun n => by dsimp [g]; ring)
  apply (Real.tendsto_one_add_pow_exp_of_tendsto hg).congr
  intro n
  change (1+g n)^n = ∫ x : unitInterval, (x:ℝ)^t ∂((Measure.pi (fun _ : Fin n => μ n)).map compactSum)
  rw [compactSum_moment _ _ ht.le]
  congr 1
  have hd := pareto_laplace_deficit (ha n) hα ht.le
  rw [hscale] at hd
  change 1 + -(J n/C) / ((n:ℝ)+1) = _
  change 1 - _ = (1 / (((n:ℝ)+1)*C)) * J n at hd
  change 1 + -(J n/C)/((n:ℝ)+1) =
    ∫ x : ℝ, Real.exp (-t * (x.toNNReal : ℝ)) ∂paretoMeasure (a n) α
  have he : -(J n/C)/((n:ℝ)+1) = -(1/(((n:ℝ)+1)*C) * J n) := by
    field_simp
  linarith only [hd, he]

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! Recover a law on the nonnegative reals from limits of the moments of
probability measures on the compact interval. The small positive exponents
rule out an atom at zero before applying the negative logarithm. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open MeasureTheory Set Filter
open scoped NNReal Topology

private noncomputable def unitPower (t : ℝ) (ht : 0 ≤ t) : BoundedContinuousFunction unitInterval ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (x : ℝ)^t, (Real.continuous_rpow_const ht).comp continuous_subtype_val⟩

/-- Compactness and continuity at zero suffice for existence of the positive stable law. -/
private theorem positiveStable_of_unitInterval_approximants {α : ℝ} (hα : 0 < α)
    (ν : ℕ → ProbabilityMeasure unitInterval)
    (hν : ∀ t : ℝ, 0 < t → Tendsto (fun n => ∫ x, (x : ℝ)^t ∂(ν n : Measure unitInterval))
      atTop (𝓝 (Real.exp (-(t^α))))) : HasPositiveStable α := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := CompactSpace.tendsto_subseq ν
  let μ : Measure unitInterval := ρ
  have hprob : IsProbabilityMeasure μ := ρ.property
  have hpow (t : ℝ) (ht : 0 < t) : (∫ x : unitInterval, (x : ℝ)^t ∂μ) = Real.exp (-(t^α)) := by
    have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ (unitPower t ht.le)
    exact tendsto_nhds_unique hc ((hν t ht).comp hφ.tendsto_atTop)
  have hmass (t : ℝ) (ht : 0 < t) : μ.real ({0} : Set unitInterval) ≤ 1 - Real.exp (-(t^α)) := by
    have hi : Integrable (fun x : unitInterval => (x : ℝ)^t) μ :=
      (unitPower t ht.le).integrable (μ := μ)
    have hdom (x : unitInterval) :
        ({0} : Set unitInterval).indicator (fun _ => (1:ℝ)) x ≤ 1 - (x:ℝ)^t := by
      by_cases h : x = 0
      · subst x; simp [Real.zero_rpow ht.ne']
      · rw [Set.indicator_of_notMem (show x ∉ ({0}:Set unitInterval) from h)]
        exact sub_nonneg.mpr (Real.rpow_le_one x.2.1 x.2.2 ht.le)
    calc
      _ = ∫ x, ({0} : Set unitInterval).indicator (fun _ => (1:ℝ)) x ∂μ :=
        (integral_indicator_one (measurableSet_singleton _)).symm
      _ ≤ ∫ x : unitInterval, 1 - (x:ℝ)^t ∂μ :=
        integral_mono ((integrable_const _).indicator (measurableSet_singleton _)) ((integrable_const _).sub hi) hdom
      _ = _ := by rw [integral_sub (integrable_const _) hi, integral_const, hpow t ht]; simp [μ]
  have hlim : Tendsto (fun t : ℝ => 1 - Real.exp (-(t^α))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => 1 - Real.exp (-(t^α))) :=
      continuous_const.sub (Real.continuous_exp.comp (Real.continuous_rpow_const hα.le).neg)
    simpa [Real.zero_rpow hα.ne'] using (hcont.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hzReal : μ.real ({0} : Set unitInterval) = 0 := le_antisymm
    (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono (fun t ht => hmass t ht))) measureReal_nonneg
  have hz : μ ({0} : Set unitInterval) = 0 := (measureReal_eq_zero_iff).mp hzReal
  have hae : ∀ᵐ x : unitInterval ∂μ, x ≠ 0 := by simpa [ae_iff] using hz
  let expand (x : unitInterval) := Real.toNNReal (-(Real.log (x : ℝ)))
  have hm : Measurable expand := by unfold expand; fun_prop
  letI : IsProbabilityMeasure (μ.map expand) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨μ.map expand, inferInstance, fun t ht => ?_⟩
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [Real.zero_rpow hα.ne']
  · rw [integral_map hm.aemeasurable (by fun_prop), ← hpow t h]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    have hx₀ : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (by
      intro H
      exact hx (Subtype.ext (by simpa using H.symm)))
    have hx₁ : Real.log (x:ℝ) ≤ 0 := Real.log_nonpos x.2.1 x.2.2
    change Real.exp (-t * ((Real.toNNReal (-(Real.log (x:ℝ))) : ℝ≥0) : ℝ)) = (x:ℝ)^t
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hx₁), Real.rpow_def_of_pos hx₀]
    congr 1
    ring

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! The positive stable probability law and its diagonal mean in finite dimensions. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

/-- For every index strictly between zero and one, there is a probability law
on the nonnegative reals with Laplace transform exp(−t^α) for all t ≥ 0. -/
private theorem positiveStable_exists {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) : HasPositiveStable α := by
  obtain ⟨ν, hν⟩ := exists_pareto_approximants hα hα₁
  exact positiveStable_of_unitInterval_approximants hα ν hν

private theorem diagonalMean_exists {r p : ℝ} (hr : 1 < r) (hrp : r < p) (n : ℕ) :
    HasDiagonalMean r p n := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hp : 0 < p := hr₀.trans hrp
  exact diagonalMean_of_positiveStable hr hrp
    (positiveStable_exists (div_pos hr₀ hp) ((div_lt_one hp).2 hrp)) n

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! The exponent 2 in every finite real dimension, by averaging the scalar
Hlawka inequality over real Gaussian projections. -/

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false



namespace HlawkaDiagonal_v1.PGeOne.BelowExponent

open MeasureTheory ProbabilityTheory HlawkaDiagonal_v1.PGeOne HlawkaDiagonal_v1.PGeOne.DiagonalConstruction
open scoped RealInnerProductSpace

private theorem gaussian_abs_integral_pos : 0 < ∫ y : ℝ, |y| ∂(gaussianReal 0 1) := by
  have hi : Integrable (fun y : ℝ => |y|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
  rw [integral_pos_iff_support_of_nonneg (fun y => abs_nonneg y) hi]
  have hs : Function.support (fun y : ℝ => |y|) = ({0} : Set ℝ)ᶜ := by
    ext y
    simp [Function.mem_support]
  have hz : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  rw [hs, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hz]
  simp

private theorem gaussian_integral_abs_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℝ E) :
    (∫ w, |L w| ∂(stdGaussian E)) = (∫ y : ℝ, |y| ∂(gaussianReal 0 1)) * ‖L‖ := by
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖L‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      gaussianReal_map_const_mul]
    simp [Real.toNNReal]
  calc
    _ = ∫ y : ℝ, |y| ∂((stdGaussian E).map L) :=
      (integral_map L.continuous.aemeasurable continuous_abs.aestronglyMeasurable).symm
    _ = ∫ y : ℝ, |‖L‖ * y| ∂(gaussianReal 0 1) := by
      rw [hmap, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
    _ = _ := by simp_rw [abs_mul, abs_of_nonneg (norm_nonneg L)]; rw [integral_const_mul, mul_comm]

/-- Constant-one Hlawka for any finite-dimensional real inner product space. -/
private theorem hilbert_hlawka (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : HasHlawkaConstant (fun x : E => ‖x‖) 1 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let D (w : E) := (innerSL ℝ w).toLinearMap.toAddMonoidHom
  have heq (x w : E) : D w x = innerSL ℝ x w := real_inner_comm _ _
  apply hlawka_of_mean (stdGaussian E) D abs _ gaussian_abs_integral_pos
    ((hasHlawkaConstant_one_iff abs).2 real_abs_hlawka)
  · intro x
    simpa only [heq] using (IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ x)).abs
  · intro x
    simpa only [heq, innerSL_apply_norm] using gaussian_integral_abs_dual (innerSL ℝ x)

/-- The mission inequality at the left endpoint holds in every real dimension. -/
private theorem hlawka_two (n : ℕ) : HasHlawkaConstant (lpNorm 2 : (Fin n → ℝ) → ℝ) 1 := by
  apply (hasHlawkaConstant_one_iff _).2
  intro x y z
  have h := (hasHlawkaConstant_one_iff _).1 (hilbert_hlawka (EuclideanSpace ℝ (Fin n)))
    (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)
  have hnorm (a : Fin n → ℝ) : lpNorm 2 a = ‖WithLp.toLp 2 a‖ := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp [DiagonalConstruction.lpNorm]
  simpa only [hnorm, WithLp.toLp_add] using h

end HlawkaDiagonal_v1.PGeOne.BelowExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# The critical exponent lies above two

The inequality `(3 / 2)² < 3` gives `2 log (3 / 2) < log 3`.
The logarithm in the denominator is positive, so the critical ratio is
greater than two. This supplies the range needed by the norm calculus.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.AboveExponent

/-- The critical real exponent of Hlawka's inequality. -/
private noncomputable def criticalExponent : ℝ := Real.log 3 / Real.log (3 / 2)

/-- The critical exponent is strictly greater than two. -/
private theorem two_lt_criticalExponent : 2 < criticalExponent := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  unfold criticalExponent
  apply (lt_div_iff₀ hlog).2
  have h := Real.log_lt_log
    (show 0 < (3 / 2 : ℝ) * (3 / 2) by norm_num)
    (show (3 / 2 : ℝ) * (3 / 2) < 3 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith

end HlawkaDiagonal_v1.PGeOne.AboveExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-! # Basic definitions for Hlawka inequalities -/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne

/-- The unit sphere of a normed additive group, as a type. -/
private abbrev unitSphere (E : Type*) [NormedAddCommGroup E] :=
  {x : E // ‖x‖ = 1}

end HlawkaDiagonal_v1.PGeOne

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# Transferring Hlawka inequalities through gap comparisons

This file isolates the last, purely ordered-algebraic step in the
Bregman--Mazur proof of the dimension-independent Schatten Hlawka bound.
If the three-body gap for one size functional is bounded above by the gap
for a model functional, while every two-body gap is bounded below by the
corresponding model gap, then a Hlawka inequality for the model transfers.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne

variable {E : Type*} [Add E]

/--
Abstract gap transfer: if the triple gap for `size` is bounded above by
that of a `model` functional, and every pair gap is bounded below by the
corresponding model gap, then a Hlawka inequality for `model` transfers
to `size` with constant `M / m`.

In the Schatten proof, the Mazur-mapped gap theorem
(`mappedTripleGap_le_ratio_mul_mappedPairGapSum`) supplies these bounds;
this utility handles the purely ordered-algebraic step.
-/
private theorem tripleGap_le_ratio_mul_pairGapSum
    (size model : E → ℝ) (m M : ℝ) (x y z : E)
    (hm : 0 < m) (hM : 0 ≤ M)
    (hTriple : tripleGap size x y z ≤ 2 * M * tripleGap model x y z)
    (hPairXY : 2 * m * pairGap model x y ≤ pairGap size x y)
    (hPairXZ : 2 * m * pairGap model x z ≤ pairGap size x z)
    (hPairYZ : 2 * m * pairGap model y z ≤ pairGap size y z)
    (hModel : tripleGap model x y z ≤ pairGapSum model x y z) :
    tripleGap size x y z ≤ (M / m) * pairGapSum size x y z := by
  have hPair : 2 * m * pairGapSum model x y z ≤ pairGapSum size x y z := by
    dsimp only [pairGapSum]
    nlinarith
  have hRatio : 0 ≤ M / m := div_nonneg hM hm.le
  have hScaled := mul_le_mul_of_nonneg_left hPair hRatio
  have hCancel :
      (M / m) * (2 * m * pairGapSum model x y z) =
        2 * M * pairGapSum model x y z := by
    field_simp [ne_of_gt hm]
  rw [hCancel] at hScaled
  calc
    tripleGap size x y z ≤ 2 * M * tripleGap model x y z := hTriple
    _ ≤ 2 * M * pairGapSum model x y z :=
      mul_le_mul_of_nonneg_left hModel (mul_nonneg (by positivity) hM)
    _ ≤ (M / m) * pairGapSum size x y z := hScaled

/--
A global form of `tripleGap_le_ratio_mul_pairGapSum`. This is the exact
logical interface between the analytic comparison layers and the final
Hlawka conclusion.
-/
private theorem hasHlawkaConstant_of_gapComparison
    (size model : E → ℝ) (m M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M)
    (hTriple : ∀ x y z,
      tripleGap size x y z ≤ 2 * M * tripleGap model x y z)
    (hPair : ∀ x y, 2 * m * pairGap model x y ≤ pairGap size x y)
    (hModel : HasHlawkaConstant model 1) :
    HasHlawkaConstant size (M / m) := by
  intro x y z
  apply tripleGap_le_ratio_mul_pairGapSum size model m M x y z hm hM
  · exact hTriple x y z
  · exact hPair x y
  · exact hPair x z
  · exact hPair y z
  · simpa only [one_mul] using hModel x y z

/-- A positive three-body gap with vanishing pair-gap sum rules out every constant. -/
private theorem no_hlawkaConstant_of_pairGapSum_eq_zero
    (size : E → ℝ) (x y z : E)
    (hTriple : 0 < tripleGap size x y z)
    (hPairs : pairGapSum size x y z = 0) :
    ∀ C : ℝ, ¬HasHlawkaConstant size C := by
  intro C hC
  have h := hC x y z
  rw [hPairs, mul_zero] at h
  exact (not_le_of_gt hTriple) h

end HlawkaDiagonal_v1.PGeOne

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# Coordinate norms for the diagonal construction

The explicit finite power sum keeps coordinate arguments independent of
the exponent-indexed `PiLp` type. Its norm laws are inherited from `PiLp`.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
private theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
private theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
private theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
private theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
private theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
private theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
private theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
private theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
private theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
private theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
private theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
private theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
private theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.val) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.val‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.val i.property, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
private theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
private theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
private theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# The cost form of the Hlawka inequality

Write `S` for the sum of the three input sizes, `T` for the total size and
`P` for the sum of the pair sizes. The two deficits are `S - T` and `2S - P`.
For a positive reciprocal constant `l`, the Hlawka inequality is therefore
equivalent to the cost bound `P ≤ (2 - l) S + l T`.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.AboveExponent

open HlawkaDiagonal_v1.PGeOne HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

section CostForm

variable {E : Type*} [Add E]

/-- The sum of the three input sizes. -/
private def inputSizeSum (size : E → ℝ) (x y z : E) : ℝ :=
  size x + size y + size z

/-- The sum of the three pair sizes. -/
private def pairSizeSum (size : E → ℝ) (x y z : E) : ℝ :=
  size (x + y) + size (x + z) + size (y + z)

/-- The triple deficit in cost notation. -/
private theorem tripleGap_eq_cost (size : E → ℝ) (x y z : E) :
    tripleGap size x y z = inputSizeSum size x y z - size (x + y + z) := rfl

/-- Each input occurs twice in the sum of the pair deficits. -/
private theorem pairGapSum_eq_cost (size : E → ℝ) (x y z : E) :
    pairGapSum size x y z = 2 * inputSizeSum size x y z - pairSizeSum size x y z := by
  unfold pairGapSum pairGap inputSizeSum pairSizeSum
  ring

/-- A positive reciprocal constant converts the deficit inequality into a cost bound. -/
private theorem hlawka_iff_cost (size : E → ℝ) {l : ℝ} (hl : 0 < l) :
    HasHlawkaConstant size (1 / l) ↔
      ∀ x y z, pairSizeSum size x y z ≤
        (2 - l) * inputSizeSum size x y z + l * size (x + y + z) := by
  constructor
  · intro h x y z
    have ht := h x y z
    rw [tripleGap_eq_cost, pairGapSum_eq_cost] at ht
    have hd : inputSizeSum size x y z - size (x + y + z) ≤
        (2 * inputSizeSum size x y z - pairSizeSum size x y z) / l := by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using ht
    have hm := (le_div_iff₀ hl).mp hd
    nlinarith
  · intro h x y z
    rw [tripleGap_eq_cost, pairGapSum_eq_cost]
    have hm : (inputSizeSum size x y z - size (x + y + z)) * l ≤
        2 * inputSizeSum size x y z - pairSizeSum size x y z := by
      nlinarith [h x y z]
    have hd := (le_div_iff₀ hl).mpr hm
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hd

end CostForm

/-- Nonnegative pair deficits allow an admissible constant to be enlarged. -/
private theorem hasHlawkaConstant_mono {p C D : ℝ} (hp : 1 ≤ p) {n : ℕ} (hCD : C ≤ D)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) D := by
  intro x y z
  exact (hC x y z).trans
    (mul_le_mul_of_nonneg_right hCD (pairGapSum_nonneg hp x y z))

end HlawkaDiagonal_v1.PGeOne.AboveExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# The cyclic comparison constant

The constant is defined from an explicit scalar formula on a fixed compact
interval. Its denominator is positive, so continuity gives an attained
maximum without presupposing the global Hlawka inequality.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

/-- The cyclic singleton norm is strictly positive for nonneg `t`. -/
private theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
private theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
private theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
private theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
private theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
private theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
private theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
private theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
private theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
private theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
private theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
private theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)

end HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# Cyclic witnesses and the necessary lower bound

The three cyclic vectors have equal norms and their ratio is the scalar
formula defining the comparison constant. Zero padding preserves all seven
norms, so the lower bound holds in every dimension at least three.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

/-- The first cyclic witness vector `(-t, 1, 1)`. -/
private def cyclicX (t : ℝ) : Fin 3 → ℝ := ![-t, 1, 1]
/-- The second cyclic witness vector `(1, -t, 1)`. -/
private def cyclicY (t : ℝ) : Fin 3 → ℝ := ![1, -t, 1]
/-- The third cyclic witness vector `(1, 1, -t)`. -/
private def cyclicZ (t : ℝ) : Fin 3 → ℝ := ![1, 1, -t]

/-- The `p`-norm of `cyclicX t` equals `cyclicA p t`. -/
private theorem lpNorm_cyclicX {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (cyclicX t) = cyclicA p t := by
  simp [lpNorm, cyclicX, cyclicA, Fin.sum_univ_three, abs_of_nonneg ht]
  congr 1
  ring

/-- The `p`-norm of `cyclicY t` equals `cyclicA p t`. -/
private theorem lpNorm_cyclicY {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (cyclicY t) = cyclicA p t := by
  simp [lpNorm, cyclicY, cyclicA, Fin.sum_univ_three, abs_of_nonneg ht]
  congr 1
  ring

/-- The `p`-norm of `cyclicZ t` equals `cyclicA p t`. -/
private theorem lpNorm_cyclicZ {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (cyclicZ t) = cyclicA p t := by
  simp [lpNorm, cyclicZ, cyclicA, Fin.sum_univ_three, abs_of_nonneg ht]
  congr 1
  ring

/-- The `p`-norm of `cyclicX + cyclicY` equals `cyclicB`. -/
private theorem lpNorm_cyclicXY (p t : ℝ) :
    lpNorm p (cyclicX t + cyclicY t) = cyclicB p t := by
  have he : cyclicX t + cyclicY t = ![1 - t, 1 - t, 2] := by
    ext i
    fin_cases i <;> simp [cyclicX, cyclicY] <;> ring
  rw [he]
  simp [lpNorm, cyclicB, Fin.sum_univ_three]
  congr 1
  ring

/-- The `p`-norm of `cyclicX + cyclicZ` equals `cyclicB`. -/
private theorem lpNorm_cyclicXZ (p t : ℝ) :
    lpNorm p (cyclicX t + cyclicZ t) = cyclicB p t := by
  have he : cyclicX t + cyclicZ t = ![1 - t, 2, 1 - t] := by
    ext i
    fin_cases i <;> simp [cyclicX, cyclicZ] <;> ring
  rw [he]
  simp [lpNorm, cyclicB, Fin.sum_univ_three]
  congr 1
  ring

/-- The `p`-norm of `cyclicY + cyclicZ` equals `cyclicB`. -/
private theorem lpNorm_cyclicYZ (p t : ℝ) :
    lpNorm p (cyclicY t + cyclicZ t) = cyclicB p t := by
  have he : cyclicY t + cyclicZ t = ![2, 1 - t, 1 - t] := by
    ext i
    fin_cases i <;> simp [cyclicY, cyclicZ] <;> ring
  rw [he]
  simp [lpNorm, cyclicB, Fin.sum_univ_three]
  congr 1
  ring

/-- The `p`-norm of the cyclic total `X + Y + Z` equals `3^(1/p) |2-t|`. -/
private theorem lpNorm_cyclicXYZ {p : ℝ} (hp : 0 < p) (t : ℝ) :
    lpNorm p (cyclicX t + cyclicY t + cyclicZ t) =
      (3 : ℝ) ^ (1 / p) * |2 - t| := by
  have he : cyclicX t + cyclicY t + cyclicZ t = fun _ ↦ 2 - t := by
    ext i
    fin_cases i <;> simp [cyclicX, cyclicY, cyclicZ] <;> ring
  rw [he, lpNorm_const hp]
  simp

/-- The triple deficit of the cyclic family equals `3A - 3^(1/p)|2-t|`. -/
private theorem cyclic_tripleGap {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    tripleGap (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) =
      3 * cyclicA p t - (3 : ℝ) ^ (1 / p) * |2 - t| := by
  rw [tripleGap, lpNorm_cyclicX ht, lpNorm_cyclicY ht, lpNorm_cyclicZ ht,
    lpNorm_cyclicXYZ hp]
  ring

/-- The pair-deficit sum of the cyclic family equals `6A - 3B`. -/
private theorem cyclic_pairGapSum {p t : ℝ} (ht : 0 ≤ t) :
    pairGapSum (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) =
      6 * cyclicA p t - 3 * cyclicB p t := by
  simp only [pairGapSum, pairGap, lpNorm_cyclicX ht, lpNorm_cyclicY ht,
    lpNorm_cyclicZ ht, lpNorm_cyclicXY, lpNorm_cyclicXZ, lpNorm_cyclicYZ]
  ring

/-- Any real Hlawka constant in dimension 3 bounds every cyclic ratio. -/
private theorem cyclicRatio_le_of_real_constant {p C : ℝ} (hp : 1 < p)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) C)
    {t : ℝ} (ht : 0 ≤ t) : cyclicRatio p t ≤ C := by
  have h := hC (cyclicX t) (cyclicY t) (cyclicZ t)
  rw [cyclic_tripleGap (zero_lt_one.trans hp) ht, cyclic_pairGapSum ht] at h
  exact (div_le_iff₀ (cyclic_denominator_pos hp ht)).mpr h

/-- A complex Hlawka constant is also a real Hlawka constant. -/
private theorem real_constant_of_complex_constant {p C : ℝ} {n : ℕ}
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C := by
  intro x y z
  have h := hC (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) (fun i ↦ (z i : ℂ))
  have hadd (u v : Fin n → ℝ) :
      (fun i ↦ (u i : ℂ)) + (fun i ↦ (v i : ℂ)) =
        fun i ↦ ((u + v) i : ℂ) := by ext; simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_ofReal] using h

/-- Any complex Hlawka constant in dimension `n ≥ 3` is at least the cyclic constant. -/
private theorem cyclicConstant_le_of_complex_constant {p C : ℝ} (hp : 1 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C) :
    cyclicConstant p ≤ C := by
  obtain ⟨t, ht, heq⟩ := cyclic_maximum_attained hp
  rw [← heq]
  exact cyclicRatio_le_of_real_constant hp
    (hasHlawkaConstant_fin_three_of_ge (zero_lt_one.trans hp) hn
      (real_constant_of_complex_constant hC)) (by linarith [ht.1])

end HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# Necessary lower bounds for a real Hlawka constant

The triple `u, -u, 0`, with `u = (1, 0, 0)`, forces the constant to be at
least one. The cyclic triples force it to be at least the cyclic maximum.
Both witnesses survive restriction from any real coordinate dimension at
least three. Neither bound uses the sharp upper inequality.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.AboveExponent

open HlawkaDiagonal_v1.PGeOne HlawkaDiagonal_v1.PGeOne.DiagonalConstruction

/-- The first coordinate unit vector in dimension three. -/
private def threeUnitVector : Fin 3 → ℝ := ![1, 0, 0]

/-- The explicit unit vector has coordinate norm one for every positive exponent. -/
@[simp]
private theorem lpNorm_threeUnitVector {p : ℝ} (hp : 0 < p) :
    lpNorm p threeUnitVector = 1 := by
  simp [lpNorm, threeUnitVector, Fin.sum_univ_three, hp.ne']

/-- The opposite-vector witness forces every real constant to be at least one. -/
private theorem one_le_of_real_constant {p C : ℝ} (hp : 0 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) : 1 ≤ C := by
  have h3 := hasHlawkaConstant_fin_three_of_ge hp hn hC
  have h := h3 threeUnitVector (-threeUnitVector) 0
  simp [tripleGap, pairGapSum, pairGap, lpNorm_zero hp, lpNorm_threeUnitVector hp] at h
  linarith

/-- The existing attained cyclic maximum is a lower bound in every dimension at least three. -/
private theorem cyclicConstant_le_of_real_constant {p C : ℝ} (hp : 1 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) : cyclicConstant p ≤ C := by
  obtain ⟨t, ht, heq⟩ := cyclic_maximum_attained hp
  rw [← heq]
  exact cyclicRatio_le_of_real_constant hp
    (hasHlawkaConstant_fin_three_of_ge (zero_lt_one.trans hp) hn hC) (by linarith [ht.1])

/-- Together the two witnesses bound any admissible constant by `max 1 K`. -/
private theorem max_one_cyclicConstant_le_of_real_constant {p C : ℝ} (hp : 1 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) :
    max 1 (cyclicConstant p) ≤ C := by
  exact max_le (one_le_of_real_constant (zero_lt_one.trans hp) hn hC)
    (cyclicConstant_le_of_real_constant hp hn hC)

end HlawkaDiagonal_v1.PGeOne.AboveExponent

end

section

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/


/-!
# Constant one from `p = 1` to the critical exponent, given the critical endpoint

The `ℓ₁` endpoint is a coordinatewise sum of Hlawka inequalities for the norm of the
coordinates; for real and complex coordinates that norm is Euclidean. Between `1` and
`log 3 / log (3 / 2)` the stable-law transfer moves the critical endpoint down. The cyclic
constant is then exactly one on the whole closed interval, at `p = 1` by direct computation.
Finally, assuming two public complex theorems, the complex least constant is the cyclic
constant for every `p ≥ 1`. Here the critical endpoint is a hypothesis `hW`, so this file
needs neither the critical certificates nor the above-exponent proof.
-/



open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.PGeOne.AllExponents

open HlawkaDiagonal_v1.PGeOne HlawkaDiagonal_v1.PGeOne.DiagonalConstruction HlawkaDiagonal_v1.PGeOne.BelowExponent

/-- The `ℓ₁` coordinate norm is the sum of the coordinate norms. -/
private theorem lpNorm_one_eq_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (x : ι → E) :
    lpNorm 1 x = ∑ i, ‖x i‖ := by
  simp [lpNorm]

/-- Constant-one Hlawka for the coordinate norm passes to the `ℓ₁` sum. -/
private theorem hlawka_lpNorm_one {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (hE : HasHlawkaConstant (fun x : E => ‖x‖) 1) :
    HasHlawkaConstant (lpNorm 1 : (ι → E) → ℝ) 1 := by
  apply (hasHlawkaConstant_one_iff _).2
  intro x y z
  have h := (hasHlawkaConstant_one_iff _).1 hE
  simp only [lpNorm_one_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h (x i) (y i) (z i)

/-- Real `ℓ₁` in every dimension. -/
private theorem hlawka_one_real (n : ℕ) : HasHlawkaConstant (lpNorm 1 : (Fin n → ℝ) → ℝ) 1 :=
  hlawka_lpNorm_one (hilbert_hlawka ℝ)

/-- Complex `ℓ₁` in every dimension: a sum of Euclidean planes. -/
private theorem hlawka_one_complex (n : ℕ) : HasHlawkaConstant (lpNorm 1 : (Fin n → ℂ) → ℝ) 1 :=
  hlawka_lpNorm_one (hilbert_hlawka ℂ)

private theorem two_lt_pW : (2 : ℝ) < Real.log 3 / Real.log (3 / 2) :=
  AboveExponent.two_lt_criticalExponent

/-- Target 1, given the critical endpoint `hW`: real constant-one Hlawka for
`1 ≤ p ≤ log 3 / log (3 / 2)`, every dimension. -/
private theorem hlawka_one_le_of_le_pW_of_critical
    (hW : ∀ n : ℕ,
      HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1) :
    ∀ p : ℝ, 1 ≤ p → p ≤ Real.log 3 / Real.log (3 / 2) → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1 := by
  intro p hp hpW n
  rcases hp.eq_or_lt with rfl | hp1
  · exact hlawka_one_real n
  rcases hpW.lt_or_eq with hlt | rfl
  · exact hlawka_of_diagonalMean (diagonalMean_exists hp1 hlt n) (hW n)
  · exact hW n

/-- At `p = 1` every cyclic ratio on `[1/2, 2]` is at most one (it is `1/2` or `t/2`). -/
private theorem cyclicRatio_one_le {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    cyclicRatio 1 t ≤ 1 := by
  obtain ⟨h1, h2⟩ := ht
  have hA : cyclicA 1 t = t + 2 := by simp [cyclicA]
  have hB : cyclicB 1 t = 2 * |1 - t| + 2 := by simp [cyclicB]
  have h3 : (3 : ℝ) ^ (1 / (1 : ℝ)) = 3 := by norm_num
  rw [cyclicRatio, hA, hB, h3, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - t)]
  rcases le_total t 1 with h | h
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), div_le_one (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith : 1 - t ≤ 0), div_le_one (by linarith)]
    linarith

/-- The cyclic constant at `p = 1` is one, attained at `t = 2`. -/
private theorem cyclicConstant_one : cyclicConstant 1 = 1 := by
  have hle : ∀ r ∈ cyclicRatio 1 '' Set.Icc (1 / 2 : ℝ) 2, r ≤ 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact cyclicRatio_one_le ht
  have hmem : (1 : ℝ) ∈ cyclicRatio 1 '' Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨2, by norm_num, cyclicRatio_two 1⟩
  unfold cyclicConstant
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hle) (le_csSup ⟨1, hle⟩ hmem)

/-- Target 2, given the critical endpoint `hW`: the cyclic constant is one for
`1 ≤ p ≤ log 3 / log (3 / 2)`. -/
private theorem cyclicConstant_eq_one_of_le_pW_of_critical
    (hW : ∀ n : ℕ,
      HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1) :
    ∀ p : ℝ, 1 ≤ p → p ≤ Real.log 3 / Real.log (3 / 2) → cyclicConstant p = 1 := by
  intro p hp hpW
  rcases hp.eq_or_lt with rfl | hp1
  · exact cyclicConstant_one
  · exact le_antisymm
      (AboveExponent.cyclicConstant_le_of_real_constant hp1 (n := 3) le_rfl
        (hlawka_one_le_of_le_pW_of_critical hW p hp hpW 3))
      (one_le_cyclicConstant hp1)

/-- Target 4, given the critical endpoint `hW`: the complex least constant is the cyclic
constant for every `p ≥ 1`, given the public complex theorem for `p ≥ 2` (`H2`) and the
public real-to-complex transfer (`HR`). -/
private theorem complex_isLeast_of_public_of_critical
    (hW : ∀ n : ℕ,
      HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1)
    (H2 : ∀ p : ℝ, 2 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p))
    (HR : ∀ p : ℝ, 1 < p → HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) →
      IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p)) :
    ∀ p : ℝ, 1 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  rcases le_or_gt 2 p with h2 | h2
  · exact H2 p h2
  have hpW : p ≤ Real.log 3 / Real.log (3 / 2) := by linarith [two_lt_pW]
  rcases hp.eq_or_lt with rfl | hp1
  · rw [cyclicConstant_one]
    refine ⟨fun n => hlawka_one_complex n, fun C hC => ?_⟩
    exact AboveExponent.one_le_of_real_constant one_pos (n := 3) le_rfl
      (real_constant_of_complex_constant (hC 3))
  · apply HR p hp1
    rw [cyclicConstant_eq_one_of_le_pW_of_critical hW p hp hpW]
    exact hlawka_one_le_of_le_pW_of_critical hW p hp hpW 3

end HlawkaDiagonal_v1.PGeOne.AllExponents

end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The sharp complex coordinate Hlawka constant in every finite dimension for every real p ≥ 1. -/
theorem solution :
    ∀ p : ℝ, 1 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  exact HlawkaDiagonal_v1.PGeOne.AllExponents.complex_isLeast_of_public_of_critical
    (HlawkaSchatten.LpThreshold.hlawka_holds_below _
      (le_of_lt HlawkaDiagonal_v1.PGeOne.AllExponents.two_lt_pW) le_rfl)
    HlawkaSchatten.DiagonalConstruction.campaign_cutoff2
    HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three
