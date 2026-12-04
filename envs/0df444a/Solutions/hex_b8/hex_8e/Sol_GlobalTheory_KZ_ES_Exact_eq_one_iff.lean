-- Prove2me | solution 1 for GlobalTheory.KZ.ES.Exact.eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:13.876865+00:00
-- url     : https://prove2.me/submissions/156dee2e-facd-4427-bfe6-78e2050573df

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
import Theorems.hex_ec.hex_bb.Thm_GlobalTheory_KZ_ES_Exact_lt_one_iff
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact
namespace GlobalTheory.KZ.ES.Exact
theorem _root_.solution {K L : Type} [Field K] [Field L] (φ : K →+* L) {W : ValuationSubring K} {W' : ValuationSubring L}
    (h : ∀ x, φ x ∈ W' ↔ x ∈ W) (x : K) : W'.valuation (φ x) = 1 ↔ W.valuation x = 1 := by
  have h1 := lt_one_iff φ h x
  have h2 := h x
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff] at h2
  rw [← not_le, ← not_le, not_iff_not] at h1
  rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
end GlobalTheory.KZ.ES.Exact
