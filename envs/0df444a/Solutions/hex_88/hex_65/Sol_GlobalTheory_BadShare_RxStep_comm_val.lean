-- Prove2me | solution 1 for GlobalTheory.BadShare.RxStep.comm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:17.91795+00:00
-- url     : https://prove2.me/submissions/0a596a90-825d-4dfd-8fd8-2670bfe1e78d

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.RxStep
namespace GlobalTheory.BadShare.RxStep
theorem _root_.solution {F : Type} [Field F] {N : ℕ} (x y : GL (Fin N) F) (e f ξ η : Fin N → F)
    (hx : x.val = 1 + Matrix.vecMulVec e ξ) (hy : y.val = 1 + Matrix.vecMulVec η f)
    (h1 : ξ ⬝ᵥ e = 0) (h2 : f ⬝ᵥ e = 0) :
    (y⁻¹ * x⁻¹ * y * x).val = 1 + Matrix.vecMulVec e (-(ξ ⬝ᵥ η) • f) := by
  have h3 : (-(ξ ⬝ᵥ η) • f) ⬝ᵥ e = 0 := by rw [smul_dotProduct, h2, smul_zero]
  have : y⁻¹ * x⁻¹ * y * x = tv e _ h3 := by
    have : y * x = x * y * tv e _ h3 := by
      apply Units.ext
      show y.val * x.val = x.val * y.val * (1 + Matrix.vecMulVec e (-(ξ ⬝ᵥ η) • f))
      rw [hx, hy]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, smul_dotProduct, h1, h2,
        zero_smul, smul_zero, Matrix.vecMulVec_zero]
      simp only [neg_smul, Matrix.vecMulVec_neg]
      abel
    rw [mul_assoc, this]; group
  rw [this]; rfl
end GlobalTheory.BadShare.RxStep
