-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.wt_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:36:22.370096+00:00
-- url     : https://prove2.me/submissions/727a43af-6fe2-4b51-9980-ff2fe53af2d7

import Mathlib
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution (i j : Fin 4) : wt j.rev i.rev = wt i j := by revert i j; decide
end UpperTheory.V.GradeZeroInterpolatingElement
