-- Prove2me | solution 2 for GlobalTheory.SemisimpleCount.mem_killed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:53.084589+00:00
-- url     : https://prove2.me/submissions/b6e5822b-d2c0-49cf-b29e-c88c338e930a

import Mathlib
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfRankEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SemisimpleCount
variable {Rg : Type} [Ring Rg] [Algebra ℂ Rg]
variable (I : Set Rg) {M N : Type} [AddCommGroup M] [Module ℂ M] [Module Rg M]
    [IsScalarTower ℂ Rg M] [AddCommGroup N] [Module ℂ N] [Module Rg N] [IsScalarTower ℂ Rg N]
theorem solution {m : M} : m ∈ killed I M ↔ ∀ x ∈ I, x • m = 0 := by 
  exact Iff.rfl
