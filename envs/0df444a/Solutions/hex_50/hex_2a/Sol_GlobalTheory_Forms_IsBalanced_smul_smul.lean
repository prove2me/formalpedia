-- Prove2me | solution 1 for GlobalTheory.Forms.IsBalanced.smul_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:56:20.676829+00:00
-- url     : https://prove2.me/submissions/8ccae2b2-0438-4a9d-90aa-8476651a16a5

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
namespace GlobalTheory.Forms
namespace IsBalanced
theorem _root_.solution {b : Bil Y A} (hb : IsBalanced O b) (w : O) (y y' : Y) :
    b (w • y) (w • y') = b y ((w * star w) • y') := by
  rw [hb, _root_.smul_smul, mul_comm]
end IsBalanced
end GlobalTheory.Forms
