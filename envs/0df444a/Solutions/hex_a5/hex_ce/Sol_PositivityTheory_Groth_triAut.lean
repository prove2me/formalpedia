-- Prove2me | solution 1 for PositivityTheory.Groth.triAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:48:33.423829+00:00
-- url     : https://prove2.me/submissions/3bf31e81-d8cf-4b26-8732-5d1269dea8c8

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_67.hex_84.Thm_PositivityTheory_Groth_ChartWirtingerDerivatives_tri_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Groth
namespace PositivityTheory.Groth
theorem _root_.solution : TriAut := fun _ w ψ h => ChartWirtingerDerivatives.tri_bij w ψ h
end PositivityTheory.Groth
