-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:30.086136+00:00
-- url     : https://prove2.me/submissions/2f7d3235-9d60-4952-90a6-89f26cd22646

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
theorem _root_.solution (N : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : ‖N a b‖ ≤ ‖N‖ := by
  have h : ‖N a b‖ ^ 2 ≤ ‖N‖ ^ 2 := by
    rw [norm_sq_eq]
    unfold fr
    calc ‖N a b‖ ^ 2 ≤ ∑ b', ‖N a b'‖ ^ 2 :=
          Finset.single_le_sum (f := fun b' => ‖N a b'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', ‖N a' b'‖ ^ 2 :=
          Finset.single_le_sum (f := fun a' => ∑ b', ‖N a' b'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
end GlobalTheory.CompanionTheory.SuppBound
