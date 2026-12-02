-- Prove2me | solution 1 for DeGiorgi.aestronglyMeasurable_divergenceRHSIntegrandOfField
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:50:40.638157+00:00
-- url     : https://prove2.me/submissions/7659dbd2-cfd2-4a1c-86a4-8565c5d5e8db

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {v : E → ℝ} (hv : MemW1pWitness 2 v Ω) :
    AEStronglyMeasurable (divergenceRHSIntegrandOfField F hv) (volume.restrict Ω) := by
  have hF_ofLp_cont : Continuous (fun y : E => (WithLp.ofLp y : Fin d → ℝ)) := by
    simpa using (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hF_ofLp :
      AEStronglyMeasurable (fun x => (WithLp.ofLp (F x) : Fin d → ℝ)) (volume.restrict Ω) :=
    hF_ofLp_cont.comp_aestronglyMeasurable hF.aestronglyMeasurable
  have hsum :
      AEMeasurable
        (∑ i : Fin d, fun x => F x i * hv.weakGrad x i)
        (volume.restrict Ω) := by
    refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
      (f := fun i x => F x i * hv.weakGrad x i) ?_
    intro i _hi
    have hFi : AEMeasurable (fun x => F x i) (volume.restrict Ω) := by
      simpa using
        (Continuous.comp_aestronglyMeasurable (continuous_apply i) hF_ofLp).aemeasurable
    exact hFi.mul (hv.weakGrad_component_memLp i).aemeasurable
  have hscalar : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := by
    intro a b
    simpa using (RCLike.inner_apply' a b)
  refine hsum.aestronglyMeasurable.congr ?_
  filter_upwards with x
  simp only [divergenceRHSIntegrandOfField, PiLp.inner_apply, hscalar, Finset.sum_apply]
end DeGiorgi
