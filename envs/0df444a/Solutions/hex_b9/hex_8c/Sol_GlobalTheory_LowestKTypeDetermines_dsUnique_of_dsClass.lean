-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.dsUnique_of_dsClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:50:25.433214+00:00
-- url     : https://prove2.me/submissions/a6a90992-baf2-4f8b-8de8-dde48f5f7a8c

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_a3.hex_10.Thm_GlobalTheory_LowestKTypeDetermines_uEquiv_symm
import Theorems.hex_c0.hex_73.Thm_GlobalTheory_LowestKTypeDetermines_uEquiv_trans
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_LowestKTypeDetermines_exists_model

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
theorem _root_.solution (h : DSClass) : DSUnique := by
  intro n ε lam H _ _ σ H' _ _ σ' hl hσ hσ'
  obtain ⟨G, _, _, π, -, key⟩ := exists_model h ε hl
  exact uEquiv_trans (key H σ hσ) (uEquiv_symm (key H' σ' hσ'))
end GlobalTheory.LowestKTypeDetermines
