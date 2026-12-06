-- Prove2me | solution 1 for GlobalTheory.GLSlice.sndIx_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:48:50.309488+00:00
-- url     : https://prove2.me/submissions/b5a649c5-6c91-4765-9fc3-d943e961a226

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {R S : Type} [CommRing R] [CommRing S] {a b : ℕ}
open GlobalTheory.LeviGA
namespace GlobalTheory.GLSlice
theorem _root_.solution {r : ℕ} (h : r ≤ a) (p : Fin (a - r)) : sndIx h p = blkEquiv h (Sum.inr p) := rfl
end GlobalTheory.GLSlice
