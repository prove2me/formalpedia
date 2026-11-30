-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gD_apply__51d482f0b6e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:30.221229+00:00
-- url     : https://prove2.me/submissions/de2600fa-55b3-4059-a3b2-bd3d7538abfb

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.CoverStep
variable {A : Type} [CommRing A] {a r t : ℕ}
namespace GlobalTheory.CompanionTheory.NullFr.CoverStep
theorem _root_.solution {m : ℕ} (M : Fx A m t) (i : Fin t) (u : A) (p : Fin m) (j : Fin t) :
    (M * gD i u) p j = if j = i then u * M p i else M p j := by
  rw [GlobalTheory.CompanionTheory.NullFr.gD, Matrix.mul_diagonal]
  by_cases h : j = i
  · subst h
    simp [mul_comm]
  · simp [h, Function.update_apply]
end GlobalTheory.CompanionTheory.NullFr.CoverStep
