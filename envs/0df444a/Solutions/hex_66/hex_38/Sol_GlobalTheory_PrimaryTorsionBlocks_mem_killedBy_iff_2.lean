-- Prove2me | solution 2 for GlobalTheory.PrimaryTorsionBlocks.mem_killedBy_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:19.91295+00:00
-- url     : https://prove2.me/submissions/03792146-4512-4d3b-a95a-87ded08bfcf3

import Mathlib
import Definitions.hex_fd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCountMultiplicativePrimePowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PrimaryTorsionBlocks
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
theorem solution {I : Ideal R} {x : M} : x ∈ killedBy (M := M) I ↔ I ≤ annOf x := by 
  exact Iff.rfl
