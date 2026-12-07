-- Prove2me | solution 2 for GlobalTheory.ShinBlock.gal_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:40.755082+00:00
-- url     : https://prove2.me/submissions/a3fc39ca-6ff3-4dc7-8926-8a62e5fd2acc

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ShinBlock
open GlobalTheory.Shin
variable {K : Type} [Field K]
theorem solution {K' : Type} [Field K'] (t : K →+* K') {n : ℕ} (x : GL (Fin n) K) :
    (gal t n x).val = x.val.map t := by 
  rfl
