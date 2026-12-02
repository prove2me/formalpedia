-- Prove2me | solution 1 for DeGiorgi.ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:34:31.822151+00:00
-- url     : https://prove2.me/submissions/8390982a-5042-4193-a37c-0c47f3fbde3a

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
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
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} {s : Set E} {Y : ℕ → ℝ}
    (hfi : IntegrableOn (fun x => |f x| ^ 2) s volume)
    (hbound : ∀ n, ∫ x in s, |f x| ^ 2 ∂volume ≤ Y n)
    (hY_tendsto : Tendsto Y atTop (nhds 0)) :
    ∀ᵐ x ∂(volume.restrict s), f x = 0 := by
  let I : ℝ := ∫ x in s, |f x| ^ 2 ∂volume
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    refine integral_nonneg ?_
    intro x
    positivity
  have hI_zero : I = 0 := by
    by_contra hI_ne
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI_ne)
    rw [Metric.tendsto_atTop] at hY_tendsto
    obtain ⟨N, hN⟩ := hY_tendsto (I / 2) (by linarith)
    have hYN_nonneg : 0 ≤ Y N := hI_nonneg.trans (hbound N)
    have hYN_lt : Y N < I / 2 := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hYN_nonneg] at hdist
    linarith [hbound N]
  have hsq_zero :
      (fun x => |f x| ^ 2) =ᵐ[volume.restrict s] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => by positivity)) hfi).1 ?_
    simpa [I] using hI_zero
  filter_upwards [hsq_zero] with x hx
  have habs_zero : |f x| = 0 := by
    exact sq_eq_zero_iff.mp hx
  exact abs_eq_zero.mp habs_zero
end DeGiorgi
