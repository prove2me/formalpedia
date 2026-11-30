-- Prove2me | solution 1 for GlobalTheory.ShinBlock.brG_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:14.656526+00:00
-- url     : https://prove2.me/submissions/a6e7d2dd-5a72-4129-9c63-55cb114a8553

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocks
import Theorems.hex_90.hex_38.Thm_GlobalTheory_ShinBlock_inPar_one
import Theorems.hex_52.hex_66.Thm_GlobalTheory_ShinBlock_br_one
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
theorem _root_.solution {a b : ℕ} : brG a b (1 : GL (Fin (a + b)) K) = 1 := by
  ext1
  rw [coe_brG inPar_one, br_one, Units.val_one]
end GlobalTheory.ShinBlock
