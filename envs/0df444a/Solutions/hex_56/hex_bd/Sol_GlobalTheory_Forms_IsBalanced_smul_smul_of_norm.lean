-- Prove2me | solution 1 for GlobalTheory.Forms.IsBalanced.smul_smul_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:23.828023+00:00
-- url     : https://prove2.me/submissions/b5685a71-ffad-403d-a271-38be1b14dfe0

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul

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
theorem _root_.solution {b : Bil Y A} (hb : IsBalanced O b) {w : O} {n : ℤ}
    (hn : (n : O) = w * star w) (y y' : Y) : b (w • y) (w • y') = n • b y y' := by
  rw [hb.smul_smul, ← hn, Int.cast_smul_eq_zsmul, map_zsmul]
end IsBalanced
end GlobalTheory.Forms
