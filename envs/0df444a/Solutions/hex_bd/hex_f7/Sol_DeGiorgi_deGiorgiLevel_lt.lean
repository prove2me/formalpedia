-- Prove2me | solution 1 for DeGiorgi.deGiorgiLevel_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:35:19.496913+00:00
-- url     : https://prove2.me/submissions/ba9dd629-ca64-4b79-9d51-11ad4798d739

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_c3.hex_00.Thm_DeGiorgi_deGiorgiTail_pos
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
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution {lamStar : ℝ} (hLamStar : 0 < lamStar) (n : ℕ) :
    deGiorgiLevel lamStar n < lamStar := by
  have htail_pos : 0 < deGiorgiTail n := deGiorgiTail_pos n
  have hone_sub_lt : 1 - deGiorgiTail n < 1 := sub_lt_self _ htail_pos
  have hmul_lt : lamStar * (1 - deGiorgiTail n) < lamStar * 1 := by
    exact mul_lt_mul_of_pos_left hone_sub_lt hLamStar
  simpa [deGiorgiLevel] using hmul_lt
end DeGiorgi
