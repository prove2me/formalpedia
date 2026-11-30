-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.psd_rsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:01:14.546058+00:00
-- url     : https://prove2.me/submissions/68143b11-77e5-4e94-892d-fffe9018c1df

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose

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
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (t • A).PosSemidef := by
  exact h.smul ht
end GlobalTheory.CompanionTheory.SuppBound
