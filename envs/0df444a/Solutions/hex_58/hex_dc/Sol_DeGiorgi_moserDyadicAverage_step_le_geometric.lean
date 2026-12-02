-- Prove2me | solution 1 for DeGiorgi.moserDyadicAverage_step_le_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:05:32.621983+00:00
-- url     : https://prove2.me/submissions/2e1d2638-9c22-4ba7-b64b-3a206c692349

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_ba.hex_02.Thm_DeGiorgi_dyadicBallAverage_mem_moserEssInterval_of_le
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_d3.hex_4f.Thm_DeGiorgi_moserDyadic_oscillation_bound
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
    (n : ℕ) :
    dist (dyadicBallAverage u x (1 / 4 : ℝ) n)
        (dyadicBallAverage u x (1 / 4 : ℝ) (n + 1))
      ≤ (1 - moserDecayAlpha A) ^ n *
          ((C_holder_Moser d / 32) * moserHolderNorm A u p₀) := by
  rcases
      dyadicBallAverage_mem_moserEssInterval_of_le
        (d := d) hd A hp₀ hsol hInt hx (n := n) (k := n) le_rfl with
    ⟨hn_lo, hn_hi⟩
  rcases
      dyadicBallAverage_mem_moserEssInterval_of_le
        (d := d) hd A hp₀ hsol hInt hx (n := n) (k := n + 1) (Nat.le_succ n) with
    ⟨hs_lo, hs_hi⟩
  have hinterval :
      |dyadicBallAverage u x (1 / 4 : ℝ) n -
          dyadicBallAverage u x (1 / 4 : ℝ) (n + 1)| ≤
        moserDyadicEssSup u x n - moserDyadicEssInf u x n := by
    have hup :
        dyadicBallAverage u x (1 / 4 : ℝ) n -
            dyadicBallAverage u x (1 / 4 : ℝ) (n + 1) ≤
          moserDyadicEssSup u x n - moserDyadicEssInf u x n := by
      linarith
    have hlo :
        -(moserDyadicEssSup u x n - moserDyadicEssInf u x n) ≤
          dyadicBallAverage u x (1 / 4 : ℝ) n -
            dyadicBallAverage u x (1 / 4 : ℝ) (n + 1) := by
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  have hosc :
      moserDyadicEssSup u x n - moserDyadicEssInf u x n ≤
        (1 - moserDecayAlpha A) ^ n *
          ((C_holder_Moser d / 32) * moserHolderNorm A u p₀) := by
    exact moserDyadic_oscillation_bound (d := d) hd A hp₀ hsol hInt hx n
  simpa [Real.dist_eq] using le_trans hinterval hosc
end DeGiorgi
