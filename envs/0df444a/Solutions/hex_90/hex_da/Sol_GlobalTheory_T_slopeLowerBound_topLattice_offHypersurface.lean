-- Prove2me | solution 1 for GlobalTheory.T.slopeLowerBound_topLattice_offHypersurface
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:27:02.856553+00:00
-- url     : https://prove2.me/submissions/b2a4f9f0-8566-4753-9ab0-b7800f264fff

import Mathlib
import Definitions.hex_cd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurface
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_d4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurfaceStatement
import Theorems.hex_12.hex_3a.Thm_GlobalTheory_HSShort_SlopeTop_slopeBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SlopeBound := by
  first | exact @GlobalTheory.HSShort.SlopeTop.slopeBound | exact GlobalTheory.HSShort.SlopeTop.slopeBound | (intros; apply GlobalTheory.HSShort.SlopeTop.slopeBound <;> assumption)
end _root_.GlobalTheory.T
