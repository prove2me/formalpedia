-- Prove2me | solution 1 for GlobalTheory.T.stabSelfDualLattice_transitive_on_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:50.268411+00:00
-- url     : https://prove2.me/submissions/2b30ec39-c19a-40f3-a780-108d8dfde1c4

import Mathlib
import Definitions.hex_e2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabSelfDualLatticeTransitiveOnLength
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabSelfDualLatticeTransitiveOnLengthStatement
import Theorems.hex_09.hex_3a.Thm_GlobalTheory_StabOrbit_stabTransitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.StabTransitive := by
  first | exact @GlobalTheory.StabOrbit.stabTransitive | exact GlobalTheory.StabOrbit.stabTransitive | (intros; apply GlobalTheory.StabOrbit.stabTransitive <;> assumption)
end _root_.GlobalTheory.T
