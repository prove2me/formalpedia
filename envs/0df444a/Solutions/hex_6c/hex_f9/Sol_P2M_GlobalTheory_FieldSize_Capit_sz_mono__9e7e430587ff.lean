-- Prove2me | solution 1 for P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:18.988055+00:00
-- url     : https://prove2.me/submissions/ae5f7031-c8fb-4de1-be42-6bfd2c765f25

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.Capit
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
namespace GlobalTheory.FieldSize.Capit
theorem _root_.solution {F : IntermediateField ℚ ℂ} {a b a' b' : ℝ} (h : Sz F a b) (ha : a ≤ a') (hb : b ≤ b') :
    Sz F a' b' := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1.trans ha, h2.trans hb⟩
end GlobalTheory.FieldSize.Capit
