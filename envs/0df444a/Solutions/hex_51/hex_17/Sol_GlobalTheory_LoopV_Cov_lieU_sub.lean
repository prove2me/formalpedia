-- Prove2me | solution 1 for GlobalTheory.LoopV.Cov.lieU_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:01.795548+00:00
-- url     : https://prove2.me/submissions/3d0cfc91-92cd-4177-9ca5-84722e8b6222

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizerStatement
import Definitions.hex_6e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRootStatement
import Definitions.hex_1b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBoundStatement
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroupStatement
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser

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
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cov
open MeasureTheory Pointwise
namespace GlobalTheory.LoopV.Cov
theorem _root_.solution {K : Type} [Field K] {N : ℕ} {Z x y : Matrix (Fin N) (Fin N) K}
    (hx : x ∈ lieU Z) (hy : y ∈ lieU Z) : x - y ∈ lieU Z := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun i j h => by rw [Matrix.sub_apply, hx1 i j h, hy1 i j h, sub_zero], fun i j h => ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hx2 i j h, hy2 i j h, sub_zero]
end GlobalTheory.LoopV.Cov
