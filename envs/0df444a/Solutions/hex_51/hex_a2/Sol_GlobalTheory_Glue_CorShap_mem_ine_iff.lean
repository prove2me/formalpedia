-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.mem_ine_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:04.073459+00:00
-- url     : https://prove2.me/submissions/66cb7ff8-4367-43f1-b547-a3d72e0893f4

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_e6.hex_7d.Thm_GlobalTheory_Glue_CorShap_stab_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
open ReciprocityTheory.Gal Pointwise
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution {A : ValuationSubring Ω} {s : Ω ≃ₐ[ℚ] Ω} :
    s ∈ Ine (F := ℚ) A ↔ Stab A s ∧ ∀ x ∈ A, A.valuation (s x - x) < 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨apply_mem_iff_of_mem_Dec h1, fun x hx => h2 x ((A.valuation_le_one_iff x).2 hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun x hx => h2 x ((A.valuation_le_one_iff x).1 hx)⟩
    show s • A = A
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact stab_inv h1 x
end GlobalTheory.Glue.CorShap
