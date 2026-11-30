-- Prove2me | solution 1 for PositivityTheory.KReal.lie_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:18:36.093127+00:00
-- url     : https://prove2.me/submissions/8cd33038-5742-4395-ae56-93b81f62ff6e

import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Theorems.hex_79.hex_81.Thm_PositivityTheory_KReal_lie2
import Theorems.hex_c1.hex_54.Thm_PositivityTheory_KReal_twAct_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (p q r s : ℕ) (τ : ℂ) : IsLie (twAct p q r s τ) := by
  intro X Y
  refine LinearMap.ext fun f => ?_
  have h := LinearMap.congr_fun (lie2 p q r s X Y) f
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
  have ht : (X * Y - Y * X).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, twAct_apply]
  rw [ht, mul_zero, zero_smul, add_zero, ← h]
  simp only [map_add, map_smul, smul_add, smul_smul]
  rw [mul_comm (τ * X.trace)]
  abel
end PositivityTheory.KReal
