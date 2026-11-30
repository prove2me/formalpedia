-- Prove2me | solution 1 for GlobalTheory.ShinBlock.gal_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:51.170414+00:00
-- url     : https://prove2.me/submissions/983833a2-34f8-4cab-9696-66f530462aac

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
namespace GlobalTheory.ShinBlock
theorem _root_.solution {K' : Type} [Field K'] (t : K →+* K') {n : ℕ} (x : GL (Fin n) K) :
    (gal t n x).val = x.val.map t := rfl
end GlobalTheory.ShinBlock
