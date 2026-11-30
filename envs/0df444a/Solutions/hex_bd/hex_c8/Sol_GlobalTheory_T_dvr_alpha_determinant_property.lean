-- Prove2me | solution 1 for GlobalTheory.T.dvr_alpha_determinant_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:56:12.540945+00:00
-- url     : https://prove2.me/submissions/a2688ad6-382c-4284-b78b-6b4395b44521

import Mathlib
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantProperty
import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_d2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantPropertyStatement
import Theorems.hex_f6.hex_cc.Thm_GlobalTheory_DetInv_exists_frame_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (α : Λ), Algebra.adjoin ℤ_[p] {α} = ⊤ → ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ D : Datum ε h Λ, ∃ Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C), (∀ l z σ, Φ ((actH D l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ) ∧ ∀ z, (∀ i, z i ∈ (algebraMap O C).range) ↔ ∀ i, ∃ f : Polynomial O, ∀ σ, Φ z σ i = algebraMap O C (f.eval (σ α)) := by
  first | exact @GlobalTheory.DetInv.exists_frame_model | exact GlobalTheory.DetInv.exists_frame_model | (intros; apply GlobalTheory.DetInv.exists_frame_model <;> assumption)
end _root_.GlobalTheory.T
