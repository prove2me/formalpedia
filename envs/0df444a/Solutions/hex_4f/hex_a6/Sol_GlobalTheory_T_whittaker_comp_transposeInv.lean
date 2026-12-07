-- Prove2me | solution 1 for GlobalTheory.T.whittaker_comp_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:27:34.816486+00:00
-- url     : https://prove2.me/submissions/11a7b6bf-637a-46b3-b726-b4fcd5f6c92c

import Mathlib
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInvStatement
import Theorems.hex_54.hex_85.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_whittaker_ti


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
theorem _root_.solution : ∀ φ : G3 → ℂ, IsLeftInvariant φ → Continuous φ → ∀ g : G3,
  FourierWhittaker.whittaker (fun g : G3 => φ (ti g)) g = tr (FourierWhittaker.whittaker φ) g := by
  first | exact @GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.whittaker_ti | exact GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.whittaker_ti | (intros; apply GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.whittaker_ti <;> assumption)
end _root_.GlobalTheory.T
