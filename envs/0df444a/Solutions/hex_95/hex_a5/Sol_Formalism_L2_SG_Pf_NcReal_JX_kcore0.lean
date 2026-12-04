-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.kcore0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:45.252619+00:00
-- url     : https://prove2.me/submissions/de0b6615-4b04-46c0-8cd6-2ffb5172d194

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_78.hex_fc.Thm_Formalism_L2_SG_Pf_NcReal_JX_cF_low
import Theorems.hex_8b.hex_16.Thm_Formalism_L2_SG_Pf_NcReal_JX_tri_conj
import Theorems.hex_03.hex_ce.Thm_Formalism_L2_SG_Pf_NcReal_JX_cK_skew
import Theorems.hex_21.hex_77.Thm_Formalism_L2_SG_Pf_NcReal_JX_skew_conj
import Theorems.hex_6b.hex_5f.Thm_Formalism_L2_SG_Pf_NcReal_JX_chart_difference_formula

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
theorem _root_.solution (cx cx' cy cy' : WlocSk.NB.CI k r → ℂ) (sx sx' : Fin r → ℝ) (b a : Fin r)
    (hAx : WlocSk.NB.cA cx = WlocSk.NB.cA cx') (hBx : WlocSk.NB.cB cx = WlocSk.NB.cB cx')
    (hAy : WlocSk.NB.cA cy = WlocSk.NB.cA cy') (hBy : WlocSk.NB.cB cy = WlocSk.NB.cB cy')
    (hΔ : ∀ c d : Fin r, b ≤ c → a ≤ d → (c, d) ≠ (b, a) → WlocSk.NB.cK cx sx c d = WlocSk.NB.cK cx' sx' c d) :
    WlocSk.NB.dlt (WlocSk.NB.phi0 cx sx) cy = WlocSk.NB.dlt (WlocSk.NB.phi0 cx' sx') cy' +
        (WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy ∧
      ((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) b a =
        WlocSk.NB.cK cx sx b a - WlocSk.NB.cK cx' sx' b a ∧
      ∀ i j, star (((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) j i) =
        -((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) i j := by
  have hFx : WlocSk.NB.cF cx = WlocSk.NB.cF cx' := by unfold WlocSk.NB.cF; rw [hAx]
  have hFy : WlocSk.NB.cF cy = WlocSk.NB.cF cy' := by unfold WlocSk.NB.cF; rw [hAy]
  have hEx : WlocSk.NB.cE cx = WlocSk.NB.cE cx' := by unfold WlocSk.NB.cE; rw [hBx, hFx]
  have hEy : WlocSk.NB.cE cy = WlocSk.NB.cE cy' := by unfold WlocSk.NB.cE; rw [hBy, hFy]
  have hM : WlocSk.NB.cM cx sx = WlocSk.NB.cM cx' sx' + (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') := by
    unfold WlocSk.NB.cM; rw [hEx]; abel
  have hskew : ∀ i j, star ((WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') j i) =
      -(WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') i j := fun i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, cK_skew, cK_skew, neg_sub_neg, neg_sub]
  have hmain : WlocSk.NB.dlt (WlocSk.NB.phi0 cx sx) cy = WlocSk.NB.dlt (WlocSk.NB.phi0 cx' sx') cy' +
      (WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy := by
    rw [chart_difference_formula, chart_difference_formula, hM, ← hFx, ← hBx, ← hFy, ← hEy, Matrix.mul_add, Matrix.add_mul, add_assoc]
  have htri : ((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) b a =
      WlocSk.NB.cK cx sx b a - WlocSk.NB.cK cx' sx' b a := by
    obtain ⟨hF0, hF1⟩ := cF_low (k := k) cy
    refine tri_conj _ _ hF0 hF1 b a fun c d hbc had hne => ?_
    rw [Matrix.sub_apply, sub_eq_zero]
    exact hΔ c d hbc had hne
  exact ⟨hmain, htri, fun i j => skew_conj (WlocSk.NB.cF cy) (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') hskew i j⟩
end Formalism.L2.SG.Pf.NcReal.JX
