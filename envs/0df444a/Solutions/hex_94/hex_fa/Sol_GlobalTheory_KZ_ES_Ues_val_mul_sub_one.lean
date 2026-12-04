-- Prove2me | solution 1 for GlobalTheory.KZ.ES.Ues.val_mul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:47:02.842088+00:00
-- url     : https://prove2.me/submissions/53d1d1fb-d167-4f16-84ed-c6087a351549

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGal
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceModularFunctionTowerLevelStatement
import Definitions.hex_1f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimesStatement
import Definitions.hex_c3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemGammaOfMul
import Definitions.hex_4a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDomGauss
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerFunctionUniformExceptionalPr
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Ues
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.Ues
theorem _root_.solution {K : Type} [Field K] (W : ValuationSubring K) {x y : K} (hx : W.valuation (x - 1) < 1)
    (hy : W.valuation (y - 1) < 1) : W.valuation (x * y - 1) < 1 := by
  have h1 : W.valuation x = 1 := by
    have e : x = 1 + (x - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (by rwa [map_mul, h1, one_mul]) hx
end GlobalTheory.KZ.ES.Ues
