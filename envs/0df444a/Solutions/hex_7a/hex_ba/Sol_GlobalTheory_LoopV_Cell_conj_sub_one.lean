-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.conj_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:05:16.476876+00:00
-- url     : https://prove2.me/submissions/2b04d6b1-8292-4689-90e2-07c185735703

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution {Z : Matrix (Fin N) (Fin N) K} (hZ : IsUnit Z.det)
    (a : Matrix (Fin N) (Fin N) K) : Z * (a - 1) * Z⁻¹ = Z * a * Z⁻¹ - 1 := by
  rw [mul_sub, mul_one, sub_mul, Matrix.mul_nonsing_inv _ hZ]
end GlobalTheory.LoopV.Cell
