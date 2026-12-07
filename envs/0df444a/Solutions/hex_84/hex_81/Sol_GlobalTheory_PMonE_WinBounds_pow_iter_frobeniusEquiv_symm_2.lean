-- Prove2me | solution 2 for GlobalTheory.PMonE.WinBounds.pow_iter_frobeniusEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:30:25.700823+00:00
-- url     : https://prove2.me/submissions/6c741559-186d-4f39-a3a7-a0e819e2c7d5

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowTEqRowS
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WindowAdditive
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusWindowSeriesTermNormLeRowBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PMonE GlobalTheory.PMonE.WinBounds
open GlobalTheory.PMonE
theorem solution {F : Type} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]
    (x : F) (m : ℕ) : (((frobeniusEquiv F p).symm)^[m] x) ^ p ^ m = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
