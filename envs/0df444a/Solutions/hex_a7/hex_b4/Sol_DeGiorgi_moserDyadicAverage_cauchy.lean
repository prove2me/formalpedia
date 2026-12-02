-- Prove2me | solution 1 for DeGiorgi.moserDyadicAverage_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:06:38.419644+00:00
-- url     : https://prove2.me/submissions/f3c7f628-68cc-4751-9a22-3d5b70dfc334

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_58.hex_dc.Thm_DeGiorgi_moserDyadicAverage_step_le_geometric
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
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
    CauchySeq (dyadicBallAverage u x (1 / 4 : ℝ)) := by
  have hratio_lt : 1 - moserDecayAlpha A < 1 := by
    linarith [moserDecayAlpha_pos (d := d) A]
  exact
    cauchySeq_of_le_geometric
      (r := 1 - moserDecayAlpha A)
      (C := (C_holder_Moser d / 32) * moserHolderNorm A u p₀)
      hratio_lt
      (by
        intro n
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (moserDyadicAverage_step_le_geometric
            (d := d) hd A hp₀ hsol hInt hx n))
end DeGiorgi
