-- Prove2me | solution 1 for GlobalTheory.SW.kern_invariant_symm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:43:57.291266+00:00
-- url     : https://prove2.me/submissions/f291b583-453b-4692-bf0e-165e5d926549

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_bf.hex_40.Thm_GlobalTheory_SW_KernSym_kZero_lmulC
import Theorems.hex_6c.hex_ce.Thm_GlobalTheory_SW_KernSym_kern_pos
import Theorems.hex_86.hex_7d.Thm_GlobalTheory_SW_KernSym_kern_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ) (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (m : ℕ) (P : Fin m → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)), Even n → (∀ j, P j ∈ Harm.rowHighest ℂ c c') → (∀ u : X.Ψ → Matrix (Fin r) (Fin r) ℂ, (∀ (τ : X.Ψ) v w, hermC τ.1 X.Gm (u τ *ᵥ v) (u τ *ᵥ w) = hermC τ.1 X.Gm v w) → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, kern X hr idx P (X.lmulC u x₁) (X.lmulC u x₂) = kern X hr idx P x₁ x₂) ∧ (∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, kern X hr idx P x₂ x₁ = conj (kern X hr idx P x₁ x₂)) ∧ ((∃ j, P j ≠ 0) → ∀ x₀ : Frame X.Ψ r, (∀ τ : X.Ψ, gram τ.1 X.Gm (mat x₀ τ) = sgnM X) → 0 < (kern X hr idx P x₀ x₀).re) :=
  fun _ _ _ _ _ X _ _ hr idx _ _ _ _ P _ _ =>
    ⟨fun _ hu x₁ _ x₂ _ => by rw [kern, kern, KernSym.kZero_lmulC X idx hu],
      fun _ h₁ _ h₂ => KernSym.kern_swap hr idx P h₁ h₂,
      fun hP _ hx => KernSym.kern_pos hr idx P hP hx⟩
end GlobalTheory.SW
