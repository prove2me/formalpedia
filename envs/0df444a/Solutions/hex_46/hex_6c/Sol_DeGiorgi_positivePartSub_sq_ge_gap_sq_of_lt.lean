-- Prove2me | solution 1 for DeGiorgi.positivePartSub_sq_ge_gap_sq_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:21.677834+00:00
-- url     : https://prove2.me/submissions/95aade93-18be-44b5-9179-27956c6b83d5

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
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
theorem _root_.solution
    {α : Type*} {u : α → ℝ} {θ lam : ℝ} {x : α}
    (hθl : θ < lam) (hxl : lam < u x) :
    (lam - θ) ^ 2 ≤ |positivePartSub u θ x| ^ 2 := by
  have hgap_pos : 0 < lam - θ := sub_pos.mpr hθl
  have hpos : 0 < u x - θ := by linarith
  have hle : lam - θ ≤ u x - θ := by linarith
  have hpp : positivePartSub u θ x = u x - θ := by
    simp [positivePartSub, max_eq_left (le_of_lt hpos)]
  rw [hpp, abs_of_nonneg (le_of_lt hpos)]
  nlinarith
end DeGiorgi
