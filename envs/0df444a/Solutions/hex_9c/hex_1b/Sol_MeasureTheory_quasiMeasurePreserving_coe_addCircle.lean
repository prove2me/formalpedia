-- Prove2me | solution 1 for MeasureTheory.quasiMeasurePreserving_coe_addCircle
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:01.021082+00:00
-- url     : https://prove2.me/submissions/a27c6938-50e4-4bbe-8acc-a1e7c77540d5


import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

section

-- Upstreaming status: looks nice and clean
-- First lemmas augment mathlib ones (or replace some proofs),
-- remaining ones are new (and can perhaps be a new file indeed).

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral

open scoped MeasureTheory NNReal ENNReal

open scoped Convolution

section AE

variable (T : ℝ) [hT : Fact (0 < T)]



variable {B : Type*} {T a : ℝ} [hT : Fact (0 < T)] (f : ℝ → B)



end AE

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

-- Add before `measurableEquivIoc`




-- Replacement for existing proof of `measurableEquivIoc` now that the proof of `measurable_toFun`
-- is extracted as a separate lemma. The name is primed here only to avoid a collision.


-- Replacement for existing proof of `measurableEquivIco` now that the proof of `measurable_toFun`
-- is extracted as a separate lemma. The name is primed here only to avoid a collision.


variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}



end AddCircle


namespace MeasureTheory

open AddCircle

variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}









theorem map_coe_addCircle_volume_eq :
    Measure.map (fun (x : ℝ) ↦ (x : AddCircle T)) volume =
      (⊤ : ℝ≥0∞) • (volume : Measure (AddCircle T)) := by
  have : (volume : Measure ℝ) =
      Measure.sum (fun (n : ℤ) ↦ volume.restrict (Ioc (n • T) ((n + 1) • T))) := by
    rw [← restrict_iUnion (Set.pairwise_disjoint_Ioc_zsmul T) (fun n ↦ measurableSet_Ioc),
      iUnion_Ioc_zsmul hT.out, restrict_univ]
  rw [this, Measure.map_sum (by fun_prop)]
  have A (n : ℤ) : Measure.map (fun (x : ℝ) ↦ (x : AddCircle T))
      (volume.restrict (Ioc (n • T) ((n + 1) • T)) ) = volume := by
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul]
    exact (AddCircle.measurePreserving_mk T (n * T)).map_eq
  simp only [A]
  ext s hs
  simp [hs]



end MeasureTheory


namespace AddCircle

section Convolution

variable {𝕜 E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] (L : E →L[𝕜] E' →L[𝕜] F) {f : ℝ → E} {g : ℝ → E'}

variable {T : ℝ} [hT : Fact (0 < T)] (a : ℝ)





end Convolution

section eLpNorm

variable {𝕜 B : Type*} [NormedAddCommGroup B]

variable (T : ℝ) [hT : Fact (0 < T)] (a a' : ℝ) {f : ℝ → B} (hf : AEStronglyMeasurable f)
include hf

















end eLpNorm

end AddCircle

end

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral
open scoped MeasureTheory NNReal ENNReal
open scoped Convolution
open MeasureTheory
open AddCircle
variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}

theorem solution :
    QuasiMeasurePreserving (fun (x : ℝ) ↦ (x : AddCircle T)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [map_coe_addCircle_volume_eq]
  exact smul_absolutelyContinuous
