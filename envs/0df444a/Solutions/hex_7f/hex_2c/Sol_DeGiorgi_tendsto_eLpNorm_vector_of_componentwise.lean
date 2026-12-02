-- Prove2me | solution 1 for DeGiorgi.tendsto_eLpNorm_vector_of_componentwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:00:46.383163+00:00
-- url     : https://prove2.me/submissions/12bed36d-5024-4609-a414-129d733ed88f

import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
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


section
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
private theorem eLpNorm_vector_le_sum_component_eLpNorm
    {Ω : Set E} {g : E → E}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    eLpNorm g 2 (volume.restrict Ω) ≤
      ∑ i : Fin d, eLpNorm (fun x => g x i) 2 (volume.restrict Ω) := by
  let μ : Measure E := volume.restrict Ω
  let s : E → ℝ := ∑ i : Fin d, fun x => ‖g x i‖
  change eLpNorm g 2 μ ≤ ∑ i : Fin d, eLpNorm (fun x => g x i) 2 μ
  have hg_ofLp :
      AEStronglyMeasurable (fun x => (WithLp.ofLp (g x) : Fin d → ℝ)) μ := by
    have hcont : Continuous (fun y : E => (WithLp.ofLp y : Fin d → ℝ)) := by
      simpa using (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
    exact hcont.comp_aestronglyMeasurable hg
  have hpoint :
      ∀ᵐ x ∂μ, ‖g x‖ ≤ s x := by
    filter_upwards with x
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, ‖g x i‖ :=
      Finset.sum_nonneg fun i hi => norm_nonneg (g x i)
    have hsq :
        ‖g x‖ ^ 2 = ∑ i : Fin d, ‖g x i‖ ^ 2 := by
      simpa using (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin d => ℝ) (g x))
    have hsum_ge :
        ∀ i : Fin d, ‖g x i‖ ≤ ∑ j : Fin d, ‖g x j‖ := by
      intro i
      exact Finset.single_le_sum (fun j hj => norm_nonneg (g x j)) (by simp)
    have hsq_le :
        ∑ i : Fin d, ‖g x i‖ ^ 2 ≤ (∑ i : Fin d, ‖g x i‖) ^ 2 := by
      calc
        ∑ i : Fin d, ‖g x i‖ ^ 2 = ∑ i : Fin d, ‖g x i‖ * ‖g x i‖ := by
          simp [pow_two]
        _ ≤ ∑ i : Fin d, ‖g x i‖ * ∑ j : Fin d, ‖g x j‖ := by
              refine Finset.sum_le_sum ?_
              intro i hi
              gcongr
              exact hsum_ge i
        _ = (∑ i : Fin d, ‖g x i‖) * ∑ j : Fin d, ‖g x j‖ := by
              rw [← Finset.sum_mul]
        _ = (∑ i : Fin d, ‖g x i‖) ^ 2 := by
              ring
    have hnorm_le : ‖g x‖ ≤ ∑ i : Fin d, ‖g x i‖ := by
      nlinarith [hsq, hsq_le, norm_nonneg (g x), hsum_nonneg]
    calc
      ‖g x‖ ≤ ∑ i : Fin d, ‖g x i‖ := hnorm_le
      _ = s x := by simp [s]
  have hs_meas :
      AEStronglyMeasurable s μ := by
    refine Finset.aestronglyMeasurable_sum (s := (Finset.univ : Finset (Fin d)))
      (f := fun i x => ‖g x i‖) ?_
    intro i hi
    exact ((continuous_apply i).comp_aestronglyMeasurable hg_ofLp).norm
  have hmono :
      eLpNorm g 2 μ ≤ eLpNorm s 2 μ := by
    exact eLpNorm_mono_ae_real hpoint
  have hsum :
      eLpNorm s 2 μ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖g x i‖) 2 μ := by
    let p : ENNReal := 2
    have hfs :
        ∀ i : Fin d, i ∈ (Finset.univ : Finset (Fin d)) →
          AEStronglyMeasurable (fun x => ‖g x i‖) μ := by
      intro i hi
      exact ((continuous_apply i).comp_aestronglyMeasurable hg_ofLp).norm
    have hp1 : (1 : ENNReal) ≤ p := by simp [p]
    have hsum' :
        eLpNorm (Finset.sum (Finset.univ : Finset (Fin d)) fun i => fun x => ‖g x i‖) p μ ≤
          Finset.sum (Finset.univ : Finset (Fin d)) fun i => eLpNorm (fun x => ‖g x i‖) p μ := by
      exact eLpNorm_sum_le (μ := μ) hfs hp1
    simpa [s, p] using hsum'
  calc
    eLpNorm g 2 μ ≤ eLpNorm s 2 μ := hmono
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖g x i‖) 2 μ := hsum
    _ = ∑ i : Fin d, eLpNorm (fun x => g x i) 2 μ := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simpa using (eLpNorm_norm (μ := μ) (p := (2 : ENNReal)) (fun x => g x i))
end DeGiorgi
end
end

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
    {Ω : Set E} {g : E → E} {gseq : ℕ → E → E}
    (hcomp_mem : ∀ n : ℕ, ∀ i : Fin d,
      MemLp (fun x => gseq n x i - g x i) 2 (volume.restrict Ω))
    (hcomp : ∀ i : Fin d,
      Tendsto (fun n => eLpNorm (fun x => gseq n x i - g x i) 2 (volume.restrict Ω))
        atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (fun x => gseq n x - g x) 2 (volume.restrict Ω))
      atTop (nhds 0) := by
  have hupper :
      ∀ n,
        eLpNorm (fun x => gseq n x - g x) 2 (volume.restrict Ω) ≤
          ∑ i : Fin d,
            eLpNorm (fun x => gseq n x i - g x i) 2 (volume.restrict Ω) := by
    intro n
    exact eLpNorm_vector_le_sum_component_eLpNorm
      ((MeasureTheory.MemLp.of_eval_piLp (fun i => hcomp_mem n i)).aestronglyMeasurable)
  have hsum :
      Tendsto
        (fun n => ∑ i : Fin d,
          eLpNorm (fun x => gseq n x i - g x i) 2 (volume.restrict Ω))
        atTop (nhds 0) := by
    simpa using tendsto_finset_sum (Finset.univ : Finset (Fin d)) (fun i _ => hcomp i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) hupper
end DeGiorgi
