-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.dsExists_of_dsClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:26.660931+00:00
-- url     : https://prove2.me/submissions/ba5af3d8-cf82-4506-aec4-1d4cd402cdce

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_05.hex_a8.Thm_GlobalTheory_LowestKTypeDetermines_isDS_of_isHCDS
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
theorem _root_.solution (h : DSClass) : DSExists := by
  intro n ε lam hl
  obtain ⟨G, _, _, π, hπ, -⟩ := exists_model h ε hl
  exact ⟨G, _, _, π, isDS_of_isHCDS hl hπ⟩
end GlobalTheory.LowestKTypeDetermines
