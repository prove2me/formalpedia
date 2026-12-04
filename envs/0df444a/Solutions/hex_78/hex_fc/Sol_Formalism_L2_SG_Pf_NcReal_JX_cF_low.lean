-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.cF_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:15.227941+00:00
-- url     : https://prove2.me/submissions/a234864e-704d-4438-bd06-36caf312b016

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_30.hex_eb.Thm_Formalism_L2_SG_Pf_NcReal_JX_adj_lowId
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_05.hex_65.Thm_WlocSk_NB_lowId_cA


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
variable {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (c : WlocSk.NB.CI k r → ℂ) :
    (∀ d a : Fin r, d < a → WlocSk.NB.cF c d a = 0) ∧ ∀ a, WlocSk.NB.cF c a a = 1 := by
  obtain ⟨h1, h2⟩ := adj_lowId (WlocSk.NB.lowId_cA c)
  refine ⟨fun d a hda => ?_, fun a => ?_⟩
  · rw [WlocSk.NB.cF, conjTranspose_apply, h1 a d hda, star_zero]
  · rw [WlocSk.NB.cF, conjTranspose_apply, h2 a, star_one]
end Formalism.L2.SG.Pf.NcReal.JX
