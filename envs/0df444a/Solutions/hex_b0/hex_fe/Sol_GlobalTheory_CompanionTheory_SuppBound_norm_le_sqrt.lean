-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.norm_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:37.499366+00:00
-- url     : https://prove2.me/submissions/4cb5dd1b-99a1-44ec-b5ab-5a6931cee004

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
import Theorems.hex_5c.hex_5f.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_sq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution {N : Matrix (Fin n) (Fin n) ℂ} {B : ℝ} (h : fr N ≤ B) : ‖N‖ ≤ √B := by
  have := Real.abs_le_sqrt (x := ‖N‖) (y := B) (by rw [norm_sq_eq]; exact h)
  rwa [abs_of_nonneg (norm_nonneg _)] at this
end GlobalTheory.CompanionTheory.SuppBound
