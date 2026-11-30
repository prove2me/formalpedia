-- Prove2me | solution 1 for GlobalTheory.SS.Dil.dd_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:55:19.728192+00:00
-- url     : https://prove2.me/submissions/814437eb-373c-4ede-8496-6c2e51a6dc88

import Mathlib
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_88.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_Imports
import Definitions.hex_2f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnramifiedIdealLocusCharacterization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.Dil
variable {R B S : Type} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra B S]
namespace GlobalTheory.SS.Dil
theorem _root_.solution : dd R B S 0 = 0 := by
  simp [dd]
end GlobalTheory.SS.Dil
