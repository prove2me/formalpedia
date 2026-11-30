-- Prove2me | solution 1 for Auto.aux_continuous_standardBumpFiniteDensity_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:50:17.427062+00:00
-- url     : https://prove2.me/submissions/fa0f15ce-05c5-4955-b825-3949424049ad

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6e.hex_ae.Thm_Auto_aux_standardBumpBaseDensity_nonneg
public import Theorems.hex_13.hex_b8.Thm_Auto_aux_standardBumpBaseDensity_integrable
public import Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable
public import Theorems.hex_2d.hex_8c.Thm_Auto_aux_continuousAt_standardBumpIntervalDensity_offBoundary

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Continuous (aux_standardBumpFiniteDensity 1) := by
  change Continuous (aux_standardBumpBaseDensity ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    aux_standardBumpIntervalDensity (aux_standardBumpRadius 0))
  rw [continuous_iff_continuousAt]
  intro x0
  change ContinuousAt (fun x : ℝ => ∫ t : ℝ, aux_standardBumpBaseDensity t *
    aux_standardBumpIntervalDensity (aux_standardBumpRadius 0) (x - t)) x0
  let r : ℝ := aux_standardBumpRadius 0
  change ContinuousAt (fun x : ℝ => ∫ t : ℝ, aux_standardBumpBaseDensity t *
    aux_standardBumpIntervalDensity r (x - t)) x0
  have hmeas (x : ℝ) : AEStronglyMeasurable
      (fun t : ℝ => aux_standardBumpBaseDensity t *
        aux_standardBumpIntervalDensity r (x - t)) volume := by
    exact aux_standardBumpBaseDensity_integrable.aestronglyMeasurable.mul
      ((aux_standardBumpIntervalDensity_integrable r).comp_sub_left x).aestronglyMeasurable
  have hbound (y : ℝ) : ‖aux_standardBumpIntervalDensity r y‖ ≤ 4 := by
    unfold aux_standardBumpIntervalDensity
    dsimp [r]
    by_cases hy : y ∈ Set.Icc (-aux_standardBumpRadius 0) (aux_standardBumpRadius 0)
    · rw [Set.indicator_of_mem hy]
      norm_num [aux_standardBumpRadius]
    · simp [hy]
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun x => hmeas x)
    (Filter.Eventually.of_forall fun x =>
      Filter.Eventually.of_forall fun t => by
        calc
          ‖aux_standardBumpBaseDensity t * aux_standardBumpIntervalDensity r (x - t)‖ =
              ‖aux_standardBumpBaseDensity t‖ *
                ‖aux_standardBumpIntervalDensity r (x - t)‖ := norm_mul _ _
          _ ≤ ‖aux_standardBumpBaseDensity t‖ * 4 :=
            mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
          _ = 4 * aux_standardBumpBaseDensity t := by
            rw [Real.norm_of_nonneg (aux_standardBumpBaseDensity_nonneg t)]
            ring)
    (aux_standardBumpBaseDensity_integrable.const_mul 4) ?_
  have hneLeft : ∀ᵐ t : ℝ ∂volume, x0 - t ≠ -r := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ x0 - t ≠ -r} = {x0 + r} := by
      ext t
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset, measure_singleton]
  have hneRight : ∀ᵐ t : ℝ ∂volume, x0 - t ≠ r := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ x0 - t ≠ r} = {x0 - r} := by
      ext t
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset, measure_singleton]
  filter_upwards [hneLeft, hneRight] with t htLeft htRight
  have hsub : ContinuousAt (fun x : ℝ => x - t) x0 :=
    continuousAt_id.sub continuousAt_const
  have hinter : ContinuousAt (fun x : ℝ => aux_standardBumpIntervalDensity r (x - t)) x0 := by
    change ContinuousAt (aux_standardBumpIntervalDensity r ∘ fun x : ℝ => x - t) x0
    exact ContinuousAt.comp (f := fun x : ℝ => x - t) (x := x0)
      (aux_continuousAt_standardBumpIntervalDensity_offBoundary r (x0 - t) htLeft htRight) hsub
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ => aux_standardBumpBaseDensity t) x0).mul
    hinter
end Auto
