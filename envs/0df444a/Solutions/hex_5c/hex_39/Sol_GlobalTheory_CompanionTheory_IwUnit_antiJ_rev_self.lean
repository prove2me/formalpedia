-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.antiJ_rev_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:31:43.267152+00:00
-- url     : https://prove2.me/submissions/67f62197-64b1-47e7-918d-f721eb51b733

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution (i : Fin n) : antiJ L n (Fin.rev i) i = 1 :=
  if_pos (by have := i.2; rw [Fin.val_rev]; omega)
end GlobalTheory.CompanionTheory.IwUnit
