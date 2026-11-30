-- Prove2me | solution 1 for GlobalTheory.T.exists_hermitian_sqrt_in_signedUnitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:45:59.554747+00:00
-- url     : https://prove2.me/submissions/6ffa47a9-4cd6-4609-b64d-bd2dc62d62ad

import Mathlib
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermitianSqrtInSignedUnitaryGroup
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermitianSqrtInSignedUnitaryGroupStatement
import Theorems.hex_d0.hex_f3.Thm_GlobalTheory_LeviIso_exists_hermitian_sqrt_mem_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (C : Matrix (Fin n) (Fin n) ℂ), C.det ≠ 0 → (Cᴴ * C) * Formalism.REAL.Jm ε * (Cᴴ * C) = Formalism.REAL.Jm ε → ∃ s : Formalism.REAL.UJ ε, (uMat s)ᴴ = uMat s ∧ uMat s * uMat s = Cᴴ * C := by
  first | exact @GlobalTheory.LeviIso.exists_hermitian_sqrt_mem_UJ | exact GlobalTheory.LeviIso.exists_hermitian_sqrt_mem_UJ | (intros; apply GlobalTheory.LeviIso.exists_hermitian_sqrt_mem_UJ <;> assumption)
end _root_.GlobalTheory.T
