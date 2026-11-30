-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:49.140561+00:00
-- url     : https://prove2.me/submissions/2a51adf0-457a-48fc-85a3-d407482bf8fd

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_b2.hex_f9.Thm_GlobalTheory_LowestKTypeDetermines_param_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace GlobalTheory.LowestKTypeDetermines
theorem _root_.solution (h : DSClass) (ε : Fin n → Bool) {lam : Fin n → ℝ} (hl : IsHCParam lam) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
      (π : Matrix (Fin n) (Fin n) ℂ → (G →L[ℂ] G)), IsHCDS ε lam π ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ → UEquiv ε σ π := by
  obtain ⟨G, _, _, π, hπ, hex⟩ := h n
  refine ⟨G ε lam, _, _, π ε lam, hπ ε lam hl, fun H _ _ σ hσ => ?_⟩
  obtain ⟨s, mu, hm, hs, he⟩ := hex ε H σ ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1⟩
  obtain ⟨rfl, rfl⟩ := param_eq hl hm hσ s hs (hπ _ _ hm) he
  exact he
end GlobalTheory.LowestKTypeDetermines
