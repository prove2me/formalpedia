-- Prove2me | solution 1 for DeGiorgi.moserExactInput_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:59.980776+00:00
-- url     : https://prove2.me/submissions/0c9b0eca-f6a3-48b3-a6b8-489ad9a9bc61

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_c7.hex_64.Thm_DeGiorgi_moserExactLeftTransition_eq_one_of_nonneg
import Theorems.hex_10.hex_be.Thm_DeGiorgi_moserExactInput_eq_self_of_nonneg_le_N
import Theorems.hex_9e.hex_4f.Thm_DeGiorgi_moserExactInput_eq_top_of_top_le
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
    {ε N t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : 0 ≤ t) :
    0 ≤ moserExactInput ε N t := by
  by_cases htN : t ≤ N
  · rw [moserExactInput_eq_self_of_nonneg_le_N (ε := ε) hε ht htN]
    exact ht
  · have htN' : N < t := lt_of_not_ge htN
    by_cases htop : N + 1 ≤ t
    · rw [moserExactInput_eq_top_of_top_le (ε := ε) htop]
      exact hN
    · have hσL : moserExactLeftTransition ε t = 1 :=
        moserExactLeftTransition_eq_one_of_nonneg (ε := ε) hε ht
      have hσR_nonneg : 0 ≤ Real.smoothTransition (N + 1 - t) := Real.smoothTransition.nonneg _
      have hσR_le : Real.smoothTransition (N + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
      dsimp [moserExactInput]
      have hterm1 : 0 ≤ t * 1 * Real.smoothTransition (N + 1 - t) := by positivity
      have hterm2 : 0 ≤ N * (1 - Real.smoothTransition (N + 1 - t)) := by
        have hfac : 0 ≤ 1 - Real.smoothTransition (N + 1 - t) := by linarith
        exact mul_nonneg hN hfac
      simp [hσL]
      linarith
end DeGiorgi
