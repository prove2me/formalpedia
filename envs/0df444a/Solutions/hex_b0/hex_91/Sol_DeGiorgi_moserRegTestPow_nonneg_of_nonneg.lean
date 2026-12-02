-- Prove2me | solution 1 for DeGiorgi.moserRegTestPow_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:24.946884+00:00
-- url     : https://prove2.me/submissions/e15000cc-f1ab-4f92-8f4c-530db3eb4ced

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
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
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : 0 ≤ t) (hp : 1 < p) :
    0 ≤ moserRegTestPow ε N p t := by
  dsimp [moserRegTestPow]
  refine sub_nonneg.mpr ?_
  refine Real.rpow_le_rpow (by linarith) ?_ (by linarith)
  have hclip_nonneg : 0 ≤ moserSmoothClip ε N t := by
    -- moserSmoothClip ε N t = t · σ₀(t/ε) · σ₁(N+1-t) + N · (1 - σ₁(N+1-t))
    -- where σ₀, σ₁ ∈ [0,1]. For t ≥ 0: both terms are nonneg.
    dsimp [moserSmoothClip]
    have hσ₀ : 0 ≤ Real.smoothTransition (t / ε) := Real.smoothTransition.nonneg _
    have hσ₁ : 0 ≤ Real.smoothTransition (N + 1 - t) := Real.smoothTransition.nonneg _
    have hσ₁_le : Real.smoothTransition (N + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
    have hterm1 : 0 ≤ t * Real.smoothTransition (t / ε) * Real.smoothTransition (N + 1 - t) := by
      positivity
    have hterm2 : 0 ≤ N * (1 - Real.smoothTransition (N + 1 - t)) := by
      exact mul_nonneg hN (by linarith)
    linarith
  linarith
end DeGiorgi
