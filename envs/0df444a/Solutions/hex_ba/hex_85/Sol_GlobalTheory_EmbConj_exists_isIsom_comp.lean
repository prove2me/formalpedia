-- Prove2me | solution 1 for GlobalTheory.EmbConj.exists_isIsom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:38:45.454571+00:00
-- url     : https://prove2.me/submissions/c3e173e8-6551-45f8-bf9f-91b7c5566c41

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
import Theorems.hex_2e.hex_62.Thm_GlobalTheory_EmbConj_exists_lift
import Theorems.hex_07.hex_b4.Thm_GlobalTheory_EmbConj_exists_algEquiv
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_EmbConj_exists_extension
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
import Theorems.hex_fa.hex_ae.Thm_GlobalTheory_PadicComplexHost_valuation_coe_eq_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EmbConj
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ]
    [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (t₀ t : Λ →+* 𝓞_ℂ_[p]),
    ∃ γ : 𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p], IsIsom ℂ_[p] (Valued.v : Valuation ℂ_[p] NNReal) γ ∧
      t = (γ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]).comp t₀ := by
  intro p _ Λ _ _ _ _ _ t₀ t
  obtain ⟨φ₀, e₀, h₀⟩ := exists_lift t₀
  obtain ⟨φ₁, e₁, h₁⟩ := exists_lift t
  obtain ⟨σ, hσ⟩ := exists_algEquiv φ₀ φ₁ h₀ h₁
  obtain ⟨γC, hc, hn⟩ := exists_extension σ
  have hn' : ∀ z, ‖γC.symm z‖ = ‖z‖ := fun z => by rw [← hn, γC.apply_symm_apply]
  let γ : 𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p] :=
    { toFun := fun x => ⟨γC x, (mem_iff_norm p _).2 ((hn _).trans_le ((mem_iff_norm p _).1 x.2))⟩
      invFun := fun x =>
        ⟨γC.symm x, (mem_iff_norm p _).2 ((hn' _).trans_le ((mem_iff_norm p _).1 x.2))⟩
      left_inv := fun x => Subtype.ext (γC.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (γC.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul γC _ _)
      map_add' := fun x y => Subtype.ext (map_add γC _ _) }
  refine ⟨γ, ⟨γC, fun x => rfl, fun z => ?_⟩, ?_⟩
  · apply NNReal.coe_injective
    rw [valuation_coe_eq_norm, valuation_coe_eq_norm, hn]
  · ext x
    change ((t x : 𝓞_ℂ_[p]) : ℂ_[p]) = γC ((t₀ x : 𝓞_ℂ_[p]) : ℂ_[p])
    rw [← e₀, ← e₁, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, hc, hσ]
end GlobalTheory.EmbConj
