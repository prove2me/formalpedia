-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusChar.isDiag_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:06:22.592811+00:00
-- url     : https://prove2.me/submissions/c5bb2ad6-f255-4293-a7cb-52072bfe9270

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
import Theorems.hex_cd.hex_8e.Thm_GlobalTheory_CompanionTheory_TorusChar_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.CompanionTheory.TorusChar
theorem _root_.solution {n : ℕ} {g : GL (Fin n) L} (h : IsDiagM g) : IsDiagM g⁻¹ := by
  intro i j hij
  rw [inv_val h, Matrix.diagonal_apply_ne _ hij]
end GlobalTheory.CompanionTheory.TorusChar
