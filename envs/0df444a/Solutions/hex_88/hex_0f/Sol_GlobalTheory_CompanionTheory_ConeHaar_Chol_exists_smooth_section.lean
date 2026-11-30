-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.exists_smooth_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:46:32.892868+00:00
-- url     : https://prove2.me/submissions/00a84a42-61be-46bf-b227-d3198325583b

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_schur_posDef
import Theorems.hex_cb.hex_b2.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_step_mul
import Theorems.hex_eb.hex_b6.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Chol
variable {n m k : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Chol
theorem _root_.solution :
    ∀ n : ℕ, ∃ σ₀ : Mat n → Mat n, ContDiffOn ℝ ∞ σ₀ {P | P.PosDef} ∧
      ∀ P : Mat n, P.PosDef → σ₀ P * (σ₀ P)ᴴ = P := by
  intro n
  induction n with
  | zero => exact ⟨id, contDiffOn_id, fun P _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨σ, hσ, hf⟩ := ih
    exact ⟨step σ, contDiffOn_step hσ, fun P hP => step_mul hP (hf _ (schur_posDef hP))⟩
end GlobalTheory.CompanionTheory.ConeHaar.Chol
