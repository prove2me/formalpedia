-- Prove2me | solution 1 for GlobalTheory.discriminant_slash_specialLinearGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:41:06.138286+00:00
-- url     : https://prove2.me/submissions/7fb08e9d-fdcc-43a8-b52e-c776aa3109ef

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_39.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqDiscriminantMulOfExpDecayCusps
import Theorems.hex_a8.hex_ad.Thm_GlobalTheory_OddFrame_isCF_coe_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (x : SL(2, ℤ)) :
    (ModularForm.discriminant ∣[(12 : ℤ)] x) = ModularForm.discriminant :=
  (isCF_coe_top CuspForm.discriminant).1 x (Subgroup.mem_top x)
end GlobalTheory
