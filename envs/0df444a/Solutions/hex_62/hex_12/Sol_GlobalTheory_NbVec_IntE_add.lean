-- Prove2me | solution 1 for GlobalTheory.NbVec.IntE.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:59:28.089226+00:00
-- url     : https://prove2.me/submissions/275f4fd6-dcd0-41d5-b4eb-02f11d9018a3

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
namespace GlobalTheory.NbVec
namespace IntE
theorem _root_.solution {D : D7} {a b : D.host.E} (ha : IntE D a) (hb : IntE D b) : IntE D (a + b) := add_mem ha hb
end IntE
end GlobalTheory.NbVec
