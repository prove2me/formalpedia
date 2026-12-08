-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_activity_mean_drift
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:30:12.538571+00:00
-- url     : https://prove2.me/submissions/15e4345e-1b54-4d0b-8aaf-d1d9984aee07
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_58.hex_05.Thm_LoeffenRenaud2010_Bridges_finite_activity_first_jump_moment
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hσ : X.σ=0)
    (hfin : X.ν (Iio (0 : ℝ)) < ⊤) :
    X.BoundedVariation ∧ LoeffenRenaud2010.meanRate X = X.drift - ∫ y in Iio (0 : ℝ), -y ∂X.ν := by
  have hI := LoeffenRenaud2010.Bridges.finite_activity_first_jump_moment X.ν hm hfin
  have hAbs : IntegrableOn (fun y : ℝ => |y|) (Iio (0 : ℝ)) X.ν := hI.abs
  have hAB : IntegrableOn (fun y : ℝ => |y|) (Ioo (-1 : ℝ) 0) X.ν :=
    hAbs.mono_set Ioo_subset_Iio_self
  have hvar : ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂X.ν < ⊤ :=
    hAB.lintegral_lt_top
  refine ⟨⟨hσ,hvar⟩,?_⟩
  have hA : Iic (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 = Iio 0 := by
    ext y
    simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
    constructor
    · rintro (h|h)
      · linarith
      · exact h.2
    · intro hy
      exact (le_or_gt y (-1)).imp_right fun h => ⟨h,hy⟩
  have hD : Disjoint (Iic (-1 : ℝ)) (Ioo (-1 : ℝ) 0) := by
    rw [Set.disjoint_left]
    exact fun _ ha hb => not_lt_of_ge ha hb.1
  have hU : (∫ y in Iio (0 : ℝ), y ∂X.ν) =
      (∫ y in Iic (-1 : ℝ), y ∂X.ν)+(∫ y in Ioo (-1 : ℝ) 0, y ∂X.ν) := by
    rw [← hA]
    exact setIntegral_union hD measurableSet_Ioo
      (hI.mono_set (fun _ h => (mem_Iic.mp h).trans_lt (by norm_num))) (hI.mono_set Ioo_subset_Iio_self)
  rw [LoeffenRenaud2010.meanRate,SpectrallyNegativeLevy.drift,integral_neg,hU]
  ring
