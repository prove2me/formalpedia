-- Prove2me | solution 1 for GlobalTheory.Shin.FlagDesc.inPar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:42:56.405296+00:00
-- url     : https://prove2.me/submissions/0443f1d1-697b-487c-87b2-a76aed02c35a

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_27.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebraStatement
import Definitions.hex_37.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTwistedConjIffDefinedOverBase
import Theorems.hex_1f.hex_1d.Thm_GlobalTheory_Shin_FlagDesc_inPar_iff_mem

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
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FlagDesc
namespace GlobalTheory.Shin.FlagDesc
theorem _root_.solution {K : Type} [Field K] {a n : ℕ} {x z : GL (Fin n) K} (hx : InPar a x) (hz : InPar a z) :
    InPar a (x * z) := by
  rw [inPar_iff_mem, Units.val_mul]
  exact (parAlg K a n).mul_mem hx hz
end GlobalTheory.Shin.FlagDesc
