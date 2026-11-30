-- Prove2me | solution 1 for GlobalTheory.FieldSize.Sz.weaken
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:35.314573+00:00
-- url     : https://prove2.me/submissions/9a9e9ae1-24dc-4d8e-8412-b834d299e6a1

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.Mem
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
namespace GlobalTheory.FieldSize
namespace Sz
theorem _root_.solution {F : IntermediateField ℚ ℂ} {a b a' b' : ℝ} (h : Sz F a b) (ha : a ≤ a') (hb : b ≤ b') :
    Sz F a' b' := by
  obtain ⟨h0, h1, h2⟩ := h
  exact ⟨h0, h1.trans ha, h2.trans hb⟩
end Sz
end GlobalTheory.FieldSize
