-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceBVBoundedEsscherOptionalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:15.987894+00:00
-- url     : https://prove2.me/submissions/c46554a0-d780-4b86-a560-9bc4314e990c

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_7b.hex_a9.Thm_Kyprianou_Ch03_esscherDensityMartingaleRightContinuousV1
import Theorems.hex_ec.hex_36.Thm_Kyprianou_Ch09_boundedMartingaleOptionalWithLocalEnvelopeV1

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch09 Kyprianou.Ch09.B1
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (hX : SourceModel P X F)
    (hBV : IsBVNegativeLevy P X ψ d S J) (β q : ℝ) (hβ : 0 ≤ β) (hq : 0 ≤ q)
    (hψ : ψ β = q) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => Real.exp (β * X (τ w) w - q * (τ w : ℝ))) P ∧
    (∫ w, Real.exp (β * X (τ w) w - q * (τ w : ℝ)) ∂P) = 1 := by
  have hSlope := sourceBVExponentSlopeAtInfinityV2 J ψ d hBV.2.2.2.2.2
  have hNA := sourceNotAntitoneOfPositiveExponentSlopeV1
    P X ψ d hX.1.start_zero hBV.2.2.1 hBV.1 hSlope
  obtain ⟨D,hDX,_,_⟩ := bvSourceModelToChapterEightV1 P F X ψ d S J hX hBV hNA
  have hBig : IntegrableOn (fun y : ℝ => Real.exp (β * y))
      {y : ℝ | 1 ≤ |y|} D.triplet.levyMeasure := by
    let μ := D.triplet.levyMeasure
    let A : Set ℝ := {y : ℝ | 1 ≤ |y|}
    have hμ : μ A < ⊤ :=
      D.triplet.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top zero_lt_one
    letI : IsFiniteMeasure (μ.restrict A) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hμ⟩
    have hn : ∀ᵐ y ∂μ, y < 0 := by
      apply ae_iff.mpr
      change μ {y : ℝ | ¬ y < 0} = 0
      rw [show {y : ℝ | ¬ y < 0} = Ici 0 by ext y; simp]
      exact D.negativeJumps
    exact (integrable_const (μ := μ.restrict A) (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
      ((ae_restrict_of_ae hn).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hy.le))
  have hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P D.X F := by
    rw [hDX]
    exact hX.2.1
  have hm := Kyprianou.Ch03.esscherDensityMartingaleRightContinuousV1
    P F D.X D.levy hNatural D.triplet D.characteristic β hBig
  dsimp only at hm
  rw [hDX, (hBV.2.2.1 β hβ 1).2, NNReal.coe_one, one_mul, Real.log_exp, hψ] at hm
  let Z := Kyprianou.Ch03.esscherDensity X β q
  let C : ℝ := Real.exp (β * (d * ((T : ℝ) + 1)))
  have hDom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w ≤ t → t ≤ τ w + 1 → ‖Z t w‖ ≤ C := by
    filter_upwards [hBV.2.2.2.1, hBV.2.2.2.2.1] with w hRep hS
    intro t _ ht
    have hSt := hS.2 0 t zero_le
    rw [hS.1] at hSt
    have hT' : (t : ℝ) ≤ (T : ℝ) + 1 := by
      exact_mod_cast ht.trans (add_le_add_left (hT w) 1)
    have hXt : X t w ≤ d * ((T : ℝ) + 1) := by
      rw [hRep]
      exact (sub_le_self _ hSt).trans (mul_le_mul_of_nonneg_left hT' hBV.1.le)
    dsimp [Z, C, Kyprianou.Ch03.esscherDensity]
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr
      ((sub_le_self _ (mul_nonneg hq (by positivity))).trans (mul_le_mul_of_nonneg_left hXt hβ))
  have hOpt := boundedMartingaleOptionalWithLocalEnvelopeV1 P F Z hm.1 hm.2
    τ hτ T hT (fun _ => C) (integrable_const C) hDom
  have hZ0 : Z 0 =ᵐ[P] (fun _ => 1) := by
    filter_upwards with w
    change Real.exp (β * X 0 w - q * ((0 : ℝ≥0) : ℝ)) = 1
    simp [hX.1.start_zero]
  rw [integral_congr_ae hZ0, integral_const] at hOpt
  simpa [Z, Kyprianou.Ch03.esscherDensity] using hOpt
