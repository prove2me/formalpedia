-- Prove2me | solution 1 for GlobalTheory.ShinBlock.brG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:13.927528+00:00
-- url     : https://prove2.me/submissions/477fad76-914a-4f21-a06a-c8b0264a381d

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocks
import Theorems.hex_f2.hex_14.Thm_GlobalTheory_ShinBlock_inPar_mul
import Theorems.hex_05.hex_07.Thm_GlobalTheory_ShinBlock_br_mul
import Theorems.hex_13.hex_97.Thm_GlobalTheory_ShinBlock_coe_brG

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
theorem _root_.solution {a b : ℕ} {x y : GL (Fin (a + b)) K} (hx : InPar a x) (hy : InPar a y) :
    brG a b (x * y) = brG a b x * brG a b y := by
  ext1
  rw [coe_brG (inPar_mul hx hy), br_mul hx, Units.val_mul, coe_brG hx, coe_brG hy]
end GlobalTheory.ShinBlock
