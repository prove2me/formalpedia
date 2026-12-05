-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceBVNormalizedTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:33:20.054908+00:00
-- url     : https://prove2.me/submissions/c5d943a3-3460-402f-8990-0ca9ff8037bc

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch04_negativeTailLaplaceLayercake
import Theorems.hex_79.hex_47.Thm_Kyprianou_Ch08_StageB_p2m86_bv_compensated_integral_exact_partition

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem weighted_tail (ν : Measure ℝ)
    (hneg : ν (Ici (0 : ℝ)) = 0)
    (hsmall : (∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal |x| ∂ν) < ⊤)
    (hcutoff : ∀ (ε : ℝ), 0 < ε → ν {x | ε ≤ |x|} < ⊤)
    (β : ℝ) (hβ : 0 < β)
    (hlayer : (∫⁻ y in Ioi (0 : ℝ), ν (Iio (-y)) * ENNReal.ofReal (Real.exp (-β*y))) =
      ∫⁻ x, ENNReal.ofReal ((1 - Real.exp (β*x))/β) ∂ν) :
    let G := fun x : ℝ => (1 - Real.exp (β*x))/β
    let K := fun y : ℝ => (ν (Iio (-y))).toReal
    Integrable G ν ∧ IntegrableOn (fun y => Real.exp (-β*y)*K y) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), Real.exp (-β*y)*K y) = ∫ x, G x ∂ν := by
  dsimp only
  let G := fun x : ℝ => (1 - Real.exp (β*x))/β
  let K := fun y : ℝ => (ν (Iio (-y))).toReal
  let F := fun y => Real.exp (-β*y)*K y
  have hmG : Measurable G := by fun_prop
  have hνle (y : ℝ) (hy : 0 < y) : ν (Iio (-y)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (hcutoff y hy)
    intro x hx
    change x < -y at hx
    change y ≤ |x|
    rw [abs_of_neg (by linarith)]
    linarith
  have hKmeas : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (Iio_subset_Iio (neg_le_neg hab))
  have hmF : Measurable F :=
    (show Measurable (fun y : ℝ => Real.exp (-β*y)) by fun_prop).mul hKmeas
  have hnG (x : ℝ) (hx : x < 0) : 0 ≤ G x := by
    apply div_nonneg _ hβ.le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hx.le))
  have hbG (x : ℝ) : G x ≤ -x := by
    apply (div_le_iff₀ hβ).mpr
    linarith [Real.add_one_le_exp (β*x)]
  have hLfin : ν (Iic (-1 : ℝ)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (hcutoff 1 zero_lt_one)
    intro x hx
    change x ≤ -1 at hx
    change 1 ≤ |x|
    rw [abs_of_neg (by linarith)]
    linarith
  have hS : IntegrableOn G (Ioo (-1 : ℝ) 0) ν := by
    have hn : 0 ≤ᵐ[ν.restrict (Ioo (-1 : ℝ) 0)] G :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => hnG x hx.2)
    refine ⟨hmG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hsmall
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_le_ofReal ((hbG x).trans_eq (abs_of_neg hx.2).symm)
  have hL : IntegrableOn G (Iic (-1 : ℝ)) ν := by
    have hn : 0 ≤ᵐ[ν.restrict (Iic (-1 : ℝ))] G :=
      (ae_restrict_mem measurableSet_Iic).mono (fun x hx => hnG x (by have : x ≤ -1 := hx; linarith))
    refine ⟨hmG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    calc
      _ ≤ ∫⁻ _ in Iic (-1 : ℝ), ENNReal.ofReal (1/β) ∂ν := by
        apply lintegral_mono
        intro x
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (β*x)]) hβ.le
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLfin
  have hnegAE : ∀ᵐ x ∂ν, x ∈ Iio (0 : ℝ) := by
    rw [ae_iff]
    change ν {x : ℝ | ¬ x < 0} = 0
    simpa only [not_lt] using (show ν {x : ℝ | 0 ≤ x} = 0 from hneg)
  have hUnion : Ioo (-1 : ℝ) 0 ∪ Iic (-1) = Iio 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Iic, mem_Iio]
    constructor
    · rintro (h | h)
      · exact h.2
      · linarith
    · intro h
      by_cases hh : x ≤ -1
      · exact Or.inr hh
      · exact Or.inl ⟨lt_of_not_ge hh, h⟩
  have hG : Integrable G ν := by
    have h := hS.union hL
    rw [hUnion, IntegrableOn, Measure.restrict_eq_self_of_ae_mem hnegAE] at h
    exact h
  have hGn : 0 ≤ᵐ[ν] G := hnegAE.mono (fun x hx => hnG x hx)
  have hFn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] F :=
    ae_of_all _ (fun y => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  have hlin :
      (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (F y)) = ∫⁻ x, ENNReal.ofReal (G x) ∂ν := by
    rw [← hlayer]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    dsimp [F, K]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (hνle y hy).ne, mul_comm]
  have hF : IntegrableOn F (Ioi 0) := by
    refine ⟨hmF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hFn).mpr ?_⟩
    rw [hlin]
    exact (hasFiniteIntegral_iff_ofReal hGn).mp hG.hasFiniteIntegral
  refine ⟨hG, hF, ?_⟩
  change (∫ y in Ioi (0 : ℝ), F y) = ∫ x, G x ∂ν
  rw [integral_eq_lintegral_of_nonneg_ae hFn hmF.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hGn hmG.aestronglyMeasurable, hlin]

private theorem bv_jump_split (ν : Measure ℝ) (hneg : ν (Ici (0 : ℝ)) = 0)
    (hsmall : (∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal |x| ∂ν) < ⊤)
    (β : ℝ)
    (hG : Integrable (fun x => (1 - Real.exp (β*x))/β) ν)
    (hPart : (∫ x, (Real.exp (β * x) - 1 -
        (if -1 < x then β * x else 0)) ∂ν) / β =
      (∫ x in Ioo (-1 : ℝ) 0, ((Real.exp (β * x) - 1) / β - x) ∂ν) +
      (∫ x in Iic (-1 : ℝ), ((Real.exp (β * x) - 1) / β) ∂ν)) :
    (∫ x, (Real.exp (β * x) - 1 -
        (if -1 < x then β * x else 0)) ∂ν) / β =
      -(∫ x, (1 - Real.exp (β * x)) / β ∂ν) - ∫ x in Ioo (-1 : ℝ) 0, x ∂ν := by
  let g : ℝ → ℝ := fun x => (1 - Real.exp (β*x))/β
  have hid : IntegrableOn (fun x : ℝ => x) (Ioo (-1 : ℝ) 0) ν :=
    ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr
      (by simpa only [Real.norm_eq_abs] using hsmall)⟩
  have hnegAE : ∀ᵐ x ∂ν, x ∈ Iio (0 : ℝ) := by
    rw [ae_iff]
    change ν {x : ℝ | ¬ x < 0} = 0
    simpa only [not_lt] using (show ν {x : ℝ | 0 ≤ x} = 0 from hneg)
  have hU : Ioo (-1 : ℝ) 0 ∪ Iic (-1) = Iio 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Iic, mem_Iio]
    constructor
    · rintro (h | h)
      · exact h.2
      · linarith
    · intro h
      by_cases hh : x ≤ -1
      · exact Or.inr hh
      · exact Or.inl ⟨lt_of_not_ge hh, h⟩
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Iic (-1)) := by
    rw [Set.disjoint_left]
    exact fun x h hx => (not_lt_of_ge hx) h.1
  have hsplit : (∫ x, g x ∂ν) =
      (∫ x in Ioo (-1 : ℝ) 0, g x ∂ν) + ∫ x in Iic (-1 : ℝ), g x ∂ν := by
    rw [← setIntegral_union hdisj measurableSet_Iic hG.integrableOn hG.integrableOn, hU,
        Measure.restrict_eq_self_of_ae_mem hnegAE]
  have heq (x : ℝ) : ((Real.exp (β*x) - 1)/β) = -g x := by
    dsimp [g]
    rw [← neg_div, neg_sub]
  rw [hPart]
  simp_rw [heq]
  have hgN : IntegrableOn (fun x => -g x) (Ioo (-1 : ℝ) 0) ν := hG.neg.integrableOn
  rw [integral_sub hgN hid, integral_neg, integral_neg]
  change -(∫ x in Ioo (-1 : ℝ) 0, g x ∂ν) - (∫ x in Ioo (-1 : ℝ) 0, x ∂ν) +
    -(∫ x in Iic (-1 : ℝ), g x ∂ν) = -(∫ x, g x ∂ν) - (∫ x in Ioo (-1 : ℝ) 0, x ∂ν)
  linarith [hsplit]

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (β : ℝ) (hβ : 0 < β) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    IntegrableOn (fun y => Real.exp (-(β * y)) * K y) (Ioi 0) ∧
    tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure β / β =
      d - ∫ y in Ioi (0 : ℝ), Real.exp (-(β * y)) * K y := by
  let ν := D.triplet.levyMeasure
  have hcut (ε : ℝ) (hε : 0 < ε) : ν {x | ε ≤ |x|} < ⊤ :=
    D.triplet.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top hε
  have h := weighted_tail ν D.negativeJumps hBV.2 hcut β hβ
    (Kyprianou.Ch04.negativeTailLaplaceLayercake ν D.negativeJumps β hβ)
  have hp := bv_jump_split ν D.negativeJumps hBV.2 β h.1
    (p2m86_bv_compensated_integral_exact_partition Ω P D hBV β hβ)
  have hrew : (∫ y in Ioi (0 : ℝ), Real.exp (-(β * y)) * descendingJumpTail ν y) =
    ∫ x, (1 - Real.exp (β * x)) / β ∂ν := by
    simpa only [neg_mul, descendingJumpTail] using h.2.2
  refine ⟨?_, ?_⟩
  · simpa only [neg_mul, descendingJumpTail] using h.2.1
  · rw [tripletLaplace, bvDrift, hBV.1, hrew]
    simp only [neg_neg, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div, add_zero]
    rw [add_div, mul_div_cancel_right₀ _ hβ.ne', hp]
    ring

