-- Prove2me | solution 1 for GlobalTheory.IntegralOfPointValues.isIntegral_inv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:59:14.542184+00:00
-- url     : https://prove2.me/submissions/ca8e83f2-2184-4dfa-bc2d-5de3569d30ae

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharacters
import Theorems.hex_25.hex_5e.Thm_GlobalTheory_IntegralOfPointValues_mem_intO_of_isIntegral
import Theorems.hex_f5.hex_3a.Thm_GlobalTheory_IntegralOfPointValues_isIntegral_inv_smul_of_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.DIV.Cons (intO)
open Polynomial
open GlobalTheory GlobalTheory.IntegralOfPointValues
namespace GlobalTheory.IntegralOfPointValues
theorem _root_.solution : ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] (B₀ B₁ : Type) [CommRing B₀] [Algebra ↥(intO C) B₀] [Module.Finite ↥(intO C) B₀] [CommRing B₁] [Algebra C B₁] [Algebra ↥(intO C) B₁] [IsScalarTower ↥(intO C) C B₁] (j : B₀ →ₐ[↥(intO C)] B₁) (x : B₀) (q : ↥(intO C)), q ≠ 0 → (∀ χ : B₀ →ₐ[↥(intO C)] ↥(intO C), q ∣ χ x) → IsIntegral ↥(intO C) (((q : C)⁻¹) • j x) := by
  intro C _ _ _ B₀ B₁ _ _ _ _ _ _ _ j x q hq h
  exact isIntegral_inv_smul_of_closed (O := ↥(intO C)) (C := C) Subtype.val_injective
    (fun z hz => ⟨⟨z, mem_intO_of_isIntegral hz⟩, rfl⟩) j x q hq h
end GlobalTheory.IntegralOfPointValues
