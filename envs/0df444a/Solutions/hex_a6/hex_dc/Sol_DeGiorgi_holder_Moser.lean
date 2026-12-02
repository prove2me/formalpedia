-- Prove2me | solution 1 for DeGiorgi.holder_Moser
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:12:44.20275+00:00
-- url     : https://prove2.me/submissions/f5b5d861-0304-4e2c-9c24-f410f4b068be

import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Definitions.hex_95.hex_58.Def_DeGiorgi_Holder_PublicEstimate
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
import Theorems.hex_b8.hex_4f.Thm_DeGiorgi_moserLowerBound_le_decayAlpha
import Theorems.hex_7f.hex_5f.Thm_DeGiorgi_moserRepresentative_ae_eq
import Theorems.hex_48.hex_44.Thm_DeGiorgi_moserRepresentative_large_distance_bound
import Theorems.hex_f0.hex_5f.Thm_DeGiorgi_moserRepresentative_small_distance_bound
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
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume) :
    ∃ v : E → ℝ,
      (∀ᵐ x ∂μ1, v x = u x) ∧
      ∃ α > 0,
        Real.exp (-(C_holder_Moser d * A.1.Λ ^ ((1 : ℝ) / 2))) ≤ α ∧
        ∀ x ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
        ∀ y ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
          |v x - v y| ≤
            C_holder_Moser d * A.1.Λ ^ ((d : ℝ) / (2 * p₀)) *
              (p₀ / (p₀ - 1)) ^ ((d : ℝ) / p₀) *
              (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) ^ ((1 : ℝ) / p₀) *
              ‖x - y‖ ^ α := by
  let α : ℝ := moserDecayAlpha A
  have hα_pos : 0 < α := by
    simpa [α] using moserDecayAlpha_pos (d := d) A
  let v : E → ℝ := moserRepresentative u
  have hvu : v =ᵐ[μ1] u :=
    moserRepresentative_ae_eq (d := d) hd A hp₀ hsol hInt
  refine ⟨v, hvu, α, hα_pos, ?_, ?_⟩
  · simpa [α] using moserLowerBound_le_decayAlpha (d := d) hd A
  · intro x hx y hy
    by_cases hxy_eq : x = y
    · subst hxy_eq
      simp [hα_pos.ne', α]
    · by_cases hlarge : (1 / 8 : ℝ) ≤ ‖x - y‖
      · simpa [v, α, moserHolderNorm, mul_assoc, mul_left_comm, mul_comm] using
          (moserRepresentative_large_distance_bound
            (d := d) hd A hp₀ hsol hInt hx hy hxy_eq hlarge)
      · have hsmall : ‖x - y‖ < (1 / 8 : ℝ) := lt_of_not_ge hlarge
        simpa [v, α, moserHolderNorm, mul_assoc, mul_left_comm, mul_comm] using
          (moserRepresentative_small_distance_bound
            (d := d) hd A hp₀ hsol hInt hx hy hxy_eq hsmall)
end DeGiorgi
