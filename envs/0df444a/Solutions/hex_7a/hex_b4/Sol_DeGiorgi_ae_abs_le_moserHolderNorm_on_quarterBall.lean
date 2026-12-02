-- Prove2me | solution 1 for DeGiorgi.ae_abs_le_moserHolderNorm_on_quarterBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:40.784303+00:00
-- url     : https://prove2.me/submissions/71098c30-d748-41b3-94b6-8c198751501c

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_ea.hex_b7.Thm_DeGiorgi_localMoserPrefactor_le_holderConstant
import Theorems.hex_a8.hex_36.Thm_DeGiorgi_moserHolderNorm_nonneg
import Theorems.hex_23.hex_cb.Thm_DeGiorgi_ae_posPart_le_localMoserBound_on_quarterBall
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_dc.hex_19.Thm_DeGiorgi_IsSolution_neg_ball
import Theorems.hex_4a.hex_b4.Thm_DeGiorgi_IsSubsolution_neg_ball
import Theorems.hex_3b.hex_24.Thm_DeGiorgi_IsSupersolution_neg_ball
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser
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
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
      |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
  have hpos :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        max (u z) 0 ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ :=
    ae_posPart_le_localMoserBound_on_quarterBall
      (d := d) hd A hp₀ hsol hInt hx
  have hnegsol : IsSolution A.1 (fun z => -u z) := by
    simpa using hsol.neg_ball (d := d) (c := (0 : E)) (r := 1) (by norm_num)
  have hnegInt :
      IntegrableOn (fun z => |(-u z)| ^ p₀) (Metric.ball (0 : E) 1) volume := by
    simpa using hInt
  have hneg :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        max (-u z) 0 ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
    simpa [moserHolderNorm, mul_assoc, mul_left_comm, mul_comm] using
      (ae_posPart_le_localMoserBound_on_quarterBall
        (d := d) hd A (u := fun z => -u z) (p₀ := p₀) hp₀ hnegsol hnegInt hx)
  have hbound_nonneg :
      0 ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
    have hpref_nonneg : 0 ≤ localMoserPrefactor (d := d) p₀ := by
      unfold localMoserPrefactor
      refine Real.rpow_nonneg ?_ _
      refine mul_nonneg ?_ ?_
      · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
      · exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    exact mul_nonneg hpref_nonneg (moserHolderNorm_nonneg (d := d) A hp₀)
  have hpref_le :
      localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ ≤
        (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
    exact mul_le_mul_of_nonneg_right
      (localMoserPrefactor_le_holderConstant (d := d) (p₀ := p₀) hp₀)
      (moserHolderNorm_nonneg (d := d) A hp₀)
  filter_upwards [hpos, hneg] with z hz_pos hz_neg
  have hz_upper :
      u z ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
    exact le_trans (le_max_left _ _) hz_pos
  have hz_lower :
      -(localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀) ≤ u z := by
    have hneg_upper : -u z ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
      exact le_trans (le_max_left _ _) hz_neg
    linarith
  have habs :
      |u z| ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
    exact abs_le.mpr ⟨hz_lower, hz_upper⟩
  exact le_trans habs hpref_le
end DeGiorgi
