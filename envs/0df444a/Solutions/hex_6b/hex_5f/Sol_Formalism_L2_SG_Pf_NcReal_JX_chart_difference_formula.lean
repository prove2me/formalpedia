-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.chart_difference_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:43.963745+00:00
-- url     : https://prove2.me/submissions/b76d2c81-2ead-4711-801b-7f5e4fa438e3

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_ea.hex_ff.Thm_WlocSk_NB_bB_mk
import Theorems.hex_9a.hex_1b.Thm_WlocSk_NB_bC_mk
import Theorems.hex_13.hex_c7.Thm_WlocSk_NB_bF_mk
import Theorems.hex_89.hex_f5.Thm_WlocSk_NB_cF_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (cx cy : WlocSk.NB.CI k r → ℂ) (sx : Fin r → ℝ) :
    WlocSk.NB.dlt (WlocSk.NB.phi0 cx sx) cy =
      (WlocSk.NB.cF cy)ᴴ * ((WlocSk.NB.cF cx)ᴴ * (WlocSk.NB.cB cx * WlocSk.NB.cE cy)) +
        (WlocSk.NB.cF cy)ᴴ * WlocSk.NB.cM cx sx * WlocSk.NB.cF cy := by
  unfold WlocSk.NB.dlt WlocSk.NB.phi0
  rw [WlocSk.NB.bF_mk, WlocSk.NB.bB_mk, WlocSk.NB.bC_mk]
  have e : (WlocSk.NB.cF cx)ᴴ * (WlocSk.NB.cC cx sx * WlocSk.NB.cF cy) = WlocSk.NB.cM cx sx * WlocSk.NB.cF cy := by
    unfold WlocSk.NB.cC
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, WlocSk.NB.cF_cA, Matrix.one_mul]
  rw [Matrix.mul_add (WlocSk.NB.cF cx)ᴴ, e, Matrix.mul_add, Matrix.mul_assoc (WlocSk.NB.cF cy)ᴴ]
end Formalism.L2.SG.Pf.NcReal.JX
