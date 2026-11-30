-- Prove2me | solution 1 for GlobalTheory.FieldSize.HasTypeNormGen.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:46:02.309261+00:00
-- url     : https://prove2.me/submissions/ca27a625-bea8-4847-b3a4-90ade6822ae2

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
variable {E : Type} [Field E] [NumberField E] (r : (E →+* ℂ) → ℕ) (n : ℕ)
variable {r n}
variable (r n)
variable {r n}
namespace GlobalTheory.FieldSize
namespace HasTypeNormGen
theorem _root_.solution {F F' : IntermediateField ℚ ℂ} (h : F ≤ F') {I : Ideal (𝓞 E)}
    (hI : HasTypeNormGen r n F I) : HasTypeNormGen r n F' I := by
  obtain ⟨β, h0, hβ⟩ := hI
  exact ⟨IntermediateField.inclusion h β, (map_ne_zero _).2 h0, fun K _ hK => hβ K (h.trans hK)⟩
end HasTypeNormGen
end GlobalTheory.FieldSize
