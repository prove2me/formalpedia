-- Prove2me | solution 1 for DeGiorgi.deGiorgiRadius_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:10.20515+00:00
-- url     : https://prove2.me/submissions/9a8a2c78-00ff-4418-9657-d674df9ca3eb

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Theorems.hex_1a.hex_e6.Thm_DeGiorgi_deGiorgiTail_sub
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
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    deGiorgiRadius n - deGiorgiRadius (n + 1) = (1 / 2 : ℝ) ^ (n + 3) := by
  calc
    deGiorgiRadius n - deGiorgiRadius (n + 1)
        = (deGiorgiTail n - deGiorgiTail (n + 1)) / 2 := by
            dsimp [deGiorgiRadius]
            ring
    _ = ((1 / 2 : ℝ) ^ (n + 2)) / 2 := by rw [deGiorgiTail_sub]
    _ = (1 / 2 : ℝ) ^ (n + 3) := by
          rw [pow_succ']
          ring
end DeGiorgi
