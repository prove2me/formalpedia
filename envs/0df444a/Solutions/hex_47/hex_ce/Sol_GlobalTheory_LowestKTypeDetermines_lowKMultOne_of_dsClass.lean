-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.lowKMultOne_of_dsClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:24.150134+00:00
-- url     : https://prove2.me/submissions/11dbc218-5f17-4986-bb19-ccc4ee2e8fcb

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_LowestKTypeDetermines_ktype_transfer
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
theorem _root_.solution (h : DSClass) : LowKMultOne := by
  intro n ε lam H _ _ σ hl hσ S S' hS hS'
  obtain ⟨G, _, _, π, hπ, key⟩ := exists_model h ε hl
  obtain ⟨T, hT⟩ := key H σ hσ
  exact Submodule.map_injective_of_injective (f := (T.toLinearEquiv : H →ₗ[ℂ] G)) T.injective
    (hπ.2.2.1.unique (ktype_transfer T hT hS) (ktype_transfer T hT hS'))
end GlobalTheory.LowestKTypeDetermines
