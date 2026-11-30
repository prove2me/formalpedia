-- Prove2me | solution 1 for GaussianSobolevReal.continuous_fderiv_toE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:39.200448+00:00
-- url     : https://prove2.me/submissions/c43499be-6d23-4a6e-8666-eaf5387c355a

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_8d.hex_79.Thm_GaussianSobolevReal_fderiv_toE1Fun

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f)
    (hf_cont : Continuous (fun x => fderiv ℝ f x)) :
    Continuous (fun x => fderiv ℝ (toE1Fun f) x) := by
  have heq : (fun x => fderiv ℝ (toE1Fun f) x) =
      fun x => (fderiv ℝ f (equivE1Real x)).comp (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ) := by
    funext x
    exact fderiv_toE1Fun f hf_diff x
  rw [heq]
  -- Show that composition with a fixed CLM on the right is continuous
  -- Use compSL.flip iso which is a continuous linear map
  let iso := (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ)
  let compWithIso : (ℝ →L[ℝ] ℝ) →L[ℝ] (GaussianSobolev.E 1 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compSL (GaussianSobolev.E 1) ℝ ℝ (RingHom.id ℝ) (RingHom.id ℝ)).flip iso
  have h1 : (fun x => (fderiv ℝ f (equivE1Real x)).comp iso) =
      compWithIso ∘ (fun x => fderiv ℝ f (equivE1Real x)) := rfl
  rw [h1]
  exact compWithIso.continuous.comp (hf_cont.comp linearIsometryEquivE1Real.continuous)
end GaussianSobolevReal
