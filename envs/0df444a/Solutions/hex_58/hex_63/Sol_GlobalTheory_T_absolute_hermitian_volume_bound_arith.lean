-- Prove2me | solution 1 for GlobalTheory.T.absolute_hermitian_volume_bound_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:04:03.163389+00:00
-- url     : https://prove2.me/submissions/dbac30e0-b021-4d31-bb0e-0dc14b80a472

import Mathlib
import Definitions.hex_c6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsoluteHermitianVolumeBoundArith
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsoluteHermitianVolumeBoundArithStatement
import Theorems.hex_7c.hex_ef.Thm_GlobalTheory_VolArith_volume_bound_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ (n : ℕ) (X : ℝ), 8 ≤ n → 2 ≤ X → 2 * Formalism.HermitianLatticesTheory.vInv E ≤ X → 2 * Formalism.HermitianLatticesTheory.fDeg E * (2 * Formalism.HermitianLatticesTheory.vInv E) ≤ X ^ 2 → volU 2 ^ Formalism.HermitianLatticesTheory.fDeg E * (4 ^ Formalism.HermitianLatticesTheory.fDeg E * (2 * Formalism.HermitianLatticesTheory.vInv E) ^ (5 * Formalism.HermitianLatticesTheory.fDeg E) * (1 + Formalism.HermitianLatticesTheory.fDeg E * Real.log (2 * Formalism.HermitianLatticesTheory.vInv E)) ^ (5 * Formalism.HermitianLatticesTheory.fDeg E)) * ∏ M ∈ Finset.Ioc 2 n, rankFac E M ≤ X ^ (n ^ 2 * Formalism.HermitianLatticesTheory.fDeg E) := by
  first | exact @GlobalTheory.VolArith.volume_bound_arith | exact GlobalTheory.VolArith.volume_bound_arith | (intros; apply GlobalTheory.VolArith.volume_bound_arith <;> assumption)
end _root_.GlobalTheory.T
