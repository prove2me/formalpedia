-- Prove2me | solution 1 for GlobalTheory.Dec.FormF.Jm_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:50:29.348697+00:00
-- url     : https://prove2.me/submissions/e7141b21-3848-467f-be3b-29c6cbf696ce

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothAddSmul
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.FormF
variable {n : ℕ}
namespace GlobalTheory.Dec.FormF
theorem _root_.solution (ε : Fin n → Bool) (s : Equiv.Perm (Fin n)) : Jm (ε ∘ s) = (Jm ε).submatrix s s := by
  unfold Formalism.REAL.Jm
  rw [Matrix.submatrix_diagonal_equiv]
  rfl
end GlobalTheory.Dec.FormF
