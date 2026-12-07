-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_comp_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:59.165028+00:00
-- url     : https://prove2.me/submissions/2fc3796f-524d-4823-bbc2-dcdc323cbb88

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInv
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_22.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInvStatement
import Theorems.hex_7c.hex_dc.Thm_GlobalTheory_CompanionTheory_TiCusp_isCuspidal_comp_ti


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
theorem _root_.solution : ∀ φ : G3 → ℂ, IsLeftInvariant φ → IsCuspidal φ → IsCuspidal (fun g : G3 => φ (ti g)) := by
  first | exact @GlobalTheory.CompanionTheory.TiCusp.isCuspidal_comp_ti | exact GlobalTheory.CompanionTheory.TiCusp.isCuspidal_comp_ti | (intros; apply GlobalTheory.CompanionTheory.TiCusp.isCuspidal_comp_ti <;> assumption)
end _root_.GlobalTheory.T
