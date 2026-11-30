-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.repG_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:10:19.406576+00:00
-- url     : https://prove2.me/submissions/20bbed43-ffd6-44a0-b7c7-593029c2c2f1

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {q : ℕ} (hq : 0 < q) (w : SL(2, ℤ)) (x : Option (Fin q)) :
    (repG hq w x).1 = (Int.castRingHom ℝ).mapMatrix (rep q w x) := rfl
end GlobalTheory.Hk.CommTD
