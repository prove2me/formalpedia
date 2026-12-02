-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverage_mem_moserEssInterval_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:03:31.879357+00:00
-- url     : https://prove2.me/submissions/3728e0a4-0bea-4d1f-83f4-cfa7db19e8a4

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_1e.hex_3a.Thm_DeGiorgi_solution_integrableOn_unitBall
import Theorems.hex_91.hex_02.Thm_DeGiorgi_ballAverage_mem_Icc_of_ae_bounds
import Theorems.hex_f0.hex_03.Thm_DeGiorgi_moserDyadicAverage_eq
import Theorems.hex_50.hex_2f.Thm_DeGiorgi_moserDyadicRadius_antitone
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_a5.hex_f9.Thm_DeGiorgi_ae_abs_le_moserHolderNorm_on_smallBall
import Theorems.hex_b3.hex_4d.Thm_DeGiorgi_ae_lower_of_ae_abs_le
import Theorems.hex_41.hex_9e.Thm_DeGiorgi_ae_upper_of_ae_abs_le
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_9b.hex_b3.Thm_DeGiorgi_moserDyadicRadius_le_quarter
import Theorems.hex_43.hex_79.Thm_DeGiorgi_moserDyadicRadius_pos
import Theorems.hex_3e.hex_70.Thm_DeGiorgi_smallBall_subset_unitBall
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {n k : ℕ} (hnk : n ≤ k) :
    moserDyadicEssInf u x n ≤ dyadicBallAverage u x (1 / 4 : ℝ) k ∧
      dyadicBallAverage u x (1 / 4 : ℝ) k ≤ moserDyadicEssSup u x n := by
  have hsub :
      Metric.ball x (moserDyadicRadius k) ⊆ Metric.ball x (moserDyadicRadius n) := by
    exact Metric.ball_subset_ball (moserDyadicRadius_antitone hnk)
  have hu_bound :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius n),
        |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
    exact
      ae_abs_le_moserHolderNorm_on_smallBall
        (d := d) hd A hp₀ hsol hInt hx
        (r := moserDyadicRadius n)
        (moserDyadicRadius_pos (n := n))
        (moserDyadicRadius_le_quarter (n := n))
  have hu_upper :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius n),
        u z ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    ae_upper_of_ae_abs_le hu_bound
  have hu_lower :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius n),
        -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ u z :=
    ae_lower_of_ae_abs_le hu_bound
  have hu_bdd_below :
      Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure x (moserDyadicRadius n))) u :=
    ⟨-((C_holder_Moser d / 64) * moserHolderNorm A u p₀), hu_lower⟩
  have hu_bdd_above :
      Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure x (moserDyadicRadius n))) u :=
    ⟨(C_holder_Moser d / 64) * moserHolderNorm A u p₀, hu_upper⟩
  have hm_outer :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius n), moserDyadicEssInf u x n ≤ u z := by
    simpa [moserDyadicEssInf] using
      (ae_essInf_le (μ := ballMeasure x (moserDyadicRadius n)) (f := u) (hf := hu_bdd_below))
  have hM_outer :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius n), u z ≤ moserDyadicEssSup u x n := by
    simpa [moserDyadicEssSup] using
      (ae_le_essSup (μ := ballMeasure x (moserDyadicRadius n)) (f := u) (hf := hu_bdd_above))
  have hm_inner :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius k), moserDyadicEssInf u x n ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset hsub hm_outer
  have hM_inner :
      ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius k), u z ≤ moserDyadicEssSup u x n :=
    ae_restrict_of_ae_restrict_of_subset hsub hM_outer
  have hu_int_unit : IntegrableOn u (Metric.ball (0 : E) 1) volume :=
    solution_integrableOn_unitBall (d := d) A hsol
  have hu_int_k : IntegrableOn u (Metric.ball x (moserDyadicRadius k)) volume := by
    refine hu_int_unit.mono_set ?_
    exact smallBall_subset_unitBall hx (moserDyadicRadius_le_quarter (n := k))
  rw [moserDyadicAverage_eq]
  exact
    (ballAverage_mem_Icc_of_ae_bounds
      (d := d) (u := u) (c := x) (r := moserDyadicRadius k)
      (m := moserDyadicEssInf u x n) (M := moserDyadicEssSup u x n)
      (moserDyadicRadius_pos (n := k)) hu_int_k hm_inner hM_inner)
end DeGiorgi
