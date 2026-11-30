-- Prove2me | solution 1 for GlobalTheory.FracBd.good_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:01.631026+00:00
-- url     : https://prove2.me/submissions/4bc06aa3-61b6-417c-9611-9e0859ae3cb3

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution {F : HahnSeries ℚ Ω} {ζ : Ω} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    (h : ∀ r, F.coeff r ∈ Subring.closure {ζ}) : Good F := by
  classical
  have hi : IsIntegral ℤ ζ := IsIntegral.of_pow hM (by rw [hζ]; exact isIntegral_one)
  have h1 : Subring.closure {ζ} ≤ (IntermediateField.adjoin ℚ (({ζ} : Finset Ω) : Set Ω)).toSubring :=
    Subring.closure_le.2 (by simpa using IntermediateField.subset_adjoin ℚ ({ζ} : Set Ω))
  have h2 : Subring.closure {ζ} ≤ (integralClosure ℤ Ω).toSubring :=
    Subring.closure_le.2 (by simpa [mem_integralClosure_iff] using hi)
  refine ⟨{ζ}, 1, one_pos, fun r => ⟨h1 (h r), ?_⟩⟩
  simpa [mem_integralClosure_iff] using h2 (h r)
end GlobalTheory.FracBd
