-- Prove2me | solution 1 for DeGiorgi.moserRegPow_le_rpow_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:43.858281+00:00
-- url     : https://prove2.me/submissions/e757cffa-c446-4d18-8cc0-4585a7dededf

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
import Theorems.hex_7f.hex_bf.Thm_DeGiorgi_moserSmoothClip_le_of_nonneg_le_N
import Theorems.hex_7a.hex_4f.Thm_DeGiorgi_moserSmoothClip_nonneg_of_nonneg_le_N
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
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 0 < p) :
    moserRegPow ε N p t ≤ (ε + t) ^ (p / 2) := by
  dsimp [moserRegPow]
  have hclip_le : moserSmoothClip ε N t ≤ t :=
    moserSmoothClip_le_of_nonneg_le_N (ε := ε) (N := N) hε hN ht0 htN
  have hclip_nn : 0 ≤ moserSmoothClip ε N t :=
    moserSmoothClip_nonneg_of_nonneg_le_N (ε := ε) (N := N) hε hN ht0 htN
  have h1 : (ε + moserSmoothClip ε N t) ^ (p / 2) ≤ (ε + t) ^ (p / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ε) (p / 2)]
end DeGiorgi
