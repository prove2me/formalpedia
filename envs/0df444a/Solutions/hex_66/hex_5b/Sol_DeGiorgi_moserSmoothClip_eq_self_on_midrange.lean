-- Prove2me | solution 1 for DeGiorgi.moserSmoothClip_eq_self_on_midrange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:39.820281+00:00
-- url     : https://prove2.me/submissions/578c7f64-e78c-4379-a921-4f0791cc2650

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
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
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (htN : t ≤ N) :
    moserSmoothClip ε N t = t := by
  have hσ₀ : Real.smoothTransition (t / ε) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hε]
    linarith
  have hσ₁ : Real.smoothTransition (N + 1 - t) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp [moserSmoothClip, hσ₀, hσ₁]
end DeGiorgi
