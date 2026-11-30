-- Prove2me | solution 1 for GlobalTheory.KronSolve.pnorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:22:34.671052+00:00
-- url     : https://prove2.me/submissions/d7a88aff-4003-422a-aab1-7901ec34ddeb

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_WeightContDiffOn
import Theorems.hex_ea.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_nfac_pos
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.KronSolve
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.KronSolve
theorem _root_.solution (X : Data E r) (L : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (x0 : Frame X.Ψ r)
    {z : V (nd X)} (hz : z ∈ OmF X x0) :
    X.pnorm L P (cpt X x0 z) ^ 2 =
      Complex.normSq (P (cpt X x0 z)) * Real.exp (-phla X L (cpt X x0 z)) := by
  have hp := OntoE.nfac_pos X x0 (la := L) hz
  have e : X.pnorm L P (cpt X x0 z) = ‖P (cpt X x0 z)‖ * X.nfac L (cpt X x0 z) := rfl
  have e2 : Real.exp (-phla X L (cpt X x0 z)) = X.nfac L (cpt X x0 z) ^ 2 := by
    have : -phla X L (cpt X x0 z) = Real.log (X.nfac L (cpt X x0 z) ^ 2) := by
      rw [Real.log_pow]; unfold phla; push_cast; ring
    rw [this, Real.exp_log (pow_pos hp 2)]
  rw [e, e2, Complex.normSq_eq_norm_sq, mul_pow]
end GlobalTheory.KronSolve
