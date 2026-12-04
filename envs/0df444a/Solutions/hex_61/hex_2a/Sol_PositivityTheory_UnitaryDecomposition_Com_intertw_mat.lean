-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.intertw_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:56.553048+00:00
-- url     : https://prove2.me/submissions/e120bbfa-b837-43be-ad24-e75179b76ae6

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.Upq.Sm
variable {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1))
variable {e} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {P : H →L[ℂ] H'}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (hP : Intertw ε' e π σ P) {h : Matrix (Fin n) (Fin n) ℂ} (hh : hᴴ * Jm ε' * h = Jm ε') (x : H) :
    P (π (emb e h) x) = σ h (P x) := by
  have h1 : (Jm ε' * hᴴ * Jm ε') * h = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc hᴴ, hh, Jm_mul_self]
  exact hP.2 ⟨⟨h, _, mul_eq_one_comm.1 h1, h1⟩, hh⟩ x
end PositivityTheory.UnitaryDecomposition.Com
