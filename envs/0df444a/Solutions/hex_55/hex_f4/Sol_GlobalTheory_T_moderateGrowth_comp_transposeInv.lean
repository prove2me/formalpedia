-- Prove2me | solution 1 for GlobalTheory.T.moderateGrowth_comp_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:47:00.629998+00:00
-- url     : https://prove2.me/submissions/79a1c87d-8ce8-41c5-93ed-6a4fbf4ce86d

import Mathlib
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInvStatement
import Theorems.hex_47.hex_26.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_hasModerateGrowth_comp_ti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ φ : G3 → ℂ, HasModerateGrowth φ → HasModerateGrowth (fun g : G3 => φ (ti g)) := by
  first | exact @GlobalTheory.CompanionTheory.UnfoldingAlt.hasModerateGrowth_comp_ti | exact GlobalTheory.CompanionTheory.UnfoldingAlt.hasModerateGrowth_comp_ti | (intros; apply GlobalTheory.CompanionTheory.UnfoldingAlt.hasModerateGrowth_comp_ti <;> assumption)
end _root_.GlobalTheory.T
