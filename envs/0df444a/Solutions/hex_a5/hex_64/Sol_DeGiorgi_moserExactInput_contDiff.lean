-- Prove2me | solution 1 for DeGiorgi.moserExactInput_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:28.04804+00:00
-- url     : https://prove2.me/submissions/8c0fed12-4aca-44ba-a61b-02b0218a02a4

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_4f.hex_60.Thm_DeGiorgi_moserExactLeftTransition_contDiff
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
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
    {ε N : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactInput ε N) := by
  have hσL :
      ContDiff ℝ (⊤ : ℕ∞) (moserExactLeftTransition ε) := by
    exact moserExactLeftTransition_contDiff (ε := ε) hε
  have hσR :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (N + 1 - t)) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => N + 1 - t) := by
      simpa using
        ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => N + 1).sub contDiff_id)
    exact Real.smoothTransition.contDiff.comp hlin
  exact ((contDiff_id.mul hσL).mul hσR).add
    (contDiff_const.mul (contDiff_const.sub hσR))
end DeGiorgi
