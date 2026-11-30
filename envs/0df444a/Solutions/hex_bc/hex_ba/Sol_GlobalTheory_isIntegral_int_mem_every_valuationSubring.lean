-- Prove2me | solution 1 for GlobalTheory.isIntegral_int_mem_every_valuationSubring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:14:54.789552+00:00
-- url     : https://prove2.me/submissions/5cda074b-9cbf-487a-b2ae-65f7ab4151ac

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_37.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {F : Type} [Field F] (V : ValuationSubring F)
    {y : F} (hy : IsIntegral ℤ y) : y ∈ V := by
  have hV : IsIntegral V y := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
  rw [← hz]
  exact z.2
end GlobalTheory
