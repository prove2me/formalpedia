-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeTailWeightedTonelli
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:40:56.654912+00:00
-- url     : https://prove2.me/submissions/c6bfa0cd-a24f-4110-927f-8399c497a4be

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (ν : Measure ℝ) [SigmaFinite ν]
    (hs : ν (Ici (0:ℝ))=0)
    (htail : ∀ y>0,ν (Iio (-y))<⊤)
    (g : ℝ → ℝ) (hg : Measurable g) (hn : ∀ y>0,0≤g y)
    (hLoc : ∀ a>0, IntegrableOn g (Ioo (0:ℝ) a))
    (hJ : Integrable (fun z : ℝ => ∫ y in Ioo (0:ℝ) (-z),g y) ν) :
    IntegrableOn (fun y => g y*(ν (Iio (-y))).toReal) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),g y*(ν (Iio (-y))).toReal)
      = ∫ z,(∫ y in Ioo (0:ℝ) (-z),g y) ∂ν := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F := {p : ℝ × ℝ | p.2 < -p.1}.indicator (fun p => ENNReal.ofReal (g p.1))
  have hFF : Measurable F :=
    (hg.comp measurable_fst).ennreal_ofReal.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
  have hN : ∀ᵐ z ∂ν,z<0 := by
    rw [ae_iff,show {z : ℝ | ¬ z<0} = Ici 0 from by ext z; simp]
    exact hs
  have hRow (y : ℝ) : (∫⁻ z,F (y,z) ∂ν) = ENNReal.ofReal (g y)*ν (Iio (-y)) := by
    change (∫⁻ z,(Iio (-y)).indicator (fun _ => ENNReal.ofReal (g y)) z ∂ν) = _
    rw [lintegral_indicator measurableSet_Iio,setLIntegral_const]
  have hCol : (fun z => ∫⁻ y,F (y,z) ∂μ) =ᵐ[ν]
      fun z => ENNReal.ofReal (∫ y in Ioo (0:ℝ) (-z),g y) := by
    filter_upwards [hN] with z hz
    have hE : (fun y : ℝ => F (y,z)) = (Iio (-z)).indicator (fun y => ENNReal.ofReal (g y)) := by
      funext y
      have H : (y,z) ∈ {p : ℝ × ℝ | p.2 < -p.1} ↔ y ∈ Iio (-z) := by
        change z < -y ↔ y < -z
        constructor <;> intro h <;> linarith
      simp only [F,indicator_apply,H]
    rw [hE,lintegral_indicator measurableSet_Iio]
    change (∫⁻ y in Iio (-z),ENNReal.ofReal (g y) ∂volume.restrict (Ioi 0))=_
    rw [Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
    exact (ofReal_integral_eq_lintegral_ofReal (hLoc _ (neg_pos.mpr hz))
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => hn y hy.1)).symm
  have hTon : (∫⁻ y,∫⁻ z,F (y,z) ∂ν ∂μ)
      = ∫⁻ z, ENNReal.ofReal (∫ y in Ioo (0:ℝ) (-z),g y) ∂ν := by
    rw [lintegral_lintegral_swap (μ := μ) (ν := ν) (f := fun y z => F (y,z)) hFF.aemeasurable,
      lintegral_congr_ae hCol]
  have ht : Measurable (fun y : ℝ => (ν (Iio (-y))).toReal) := by
    let H := {p : ℝ × ℝ | p.2 < -p.1}.indicator (fun _ => (1:ℝ≥0∞))
    have hh : Measurable H :=
      measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
    have e (s : ℝ) : (∫⁻ z,H (s,z) ∂ν)=ν (Iio (-s)) := by
      change (∫⁻ z,(Iio (-s)).indicator (fun _ => (1:ℝ≥0∞)) z ∂ν)=_
      rw [lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul]
    simp_rw [← e]
    exact hh.lintegral_prod_right'.ennreal_toReal
  let G (y : ℝ) := g y*(ν (Iio (-y))).toReal
  have hGm : Measurable G := hg.mul ht
  have hGn : ∀ᵐ y ∂μ,0≤G y := (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
    mul_nonneg (hn y hy) ENNReal.toReal_nonneg
  have hGG : (fun y => ENNReal.ofReal (G y)) =ᵐ[μ] fun y => ∫⁻ z,F (y,z) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    rw [hRow,show G y = g y*(ν (Iio (-y))).toReal from rfl,
      ENNReal.ofReal_mul (hn y hy),ENNReal.ofReal_toReal (htail y hy).ne]
  have hJn : ∀ᵐ z ∂ν,0≤∫ y in Ioo (0:ℝ) (-z),g y := by
    filter_upwards [hN] with z _
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => hn y hy.1)
  have hΘ : (∫⁻ y,ENNReal.ofReal (G y) ∂μ) = ENNReal.ofReal (∫ z,(∫ y in Ioo (0:ℝ) (-z),g y) ∂ν) := by
    rw [lintegral_congr_ae hGG,hTon,← ofReal_integral_eq_lintegral_ofReal hJ hJn]
  have hi : Integrable G μ := by
    refine ⟨hGm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_enorm_of_ae_nonneg hGn,hΘ]
    exact ENNReal.ofReal_lt_top
  exact ⟨hi,(integral_eq_lintegral_of_nonneg_ae hGn hGm.aestronglyMeasurable).trans
   ((congrArg ENNReal.toReal hΘ).trans (ENNReal.toReal_ofReal (integral_nonneg_of_ae hJn)))⟩
