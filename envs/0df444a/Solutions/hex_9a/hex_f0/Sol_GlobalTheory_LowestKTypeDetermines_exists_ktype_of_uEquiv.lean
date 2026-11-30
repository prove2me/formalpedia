-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.exists_ktype_of_uEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:15.24775+00:00
-- url     : https://prove2.me/submissions/85ebdbdb-2fcf-41d5-a6af-b3d28b7e3eac

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_LowestKTypeDetermines_ktype_transfer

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
theorem _root_.solution (h : UEquiv ε σ τ) {Λ : Fin n → ℝ} (hS : ∃ S, IsKTypeOf ε σ Λ S) :
    ∃ S, IsKTypeOf ε τ Λ S := by
  obtain ⟨T, h⟩ := h
  obtain ⟨S, hS⟩ := hS
  exact ⟨_, ktype_transfer T h hS⟩
end GlobalTheory.LowestKTypeDetermines
