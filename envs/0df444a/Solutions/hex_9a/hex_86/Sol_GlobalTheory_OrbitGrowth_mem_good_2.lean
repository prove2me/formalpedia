-- Prove2me | solution 2 for GlobalTheory.OrbitGrowth.mem_good
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:04.385473+00:00
-- url     : https://prove2.me/submissions/73239e00-f8d2-40ea-bbfd-cdda8c587f5e

import Mathlib
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OrbitGrowth
variable {M : Type} [AddCommGroup M] [Module ℂ M]
theorem solution {A : Subalgebra ℂ (Module.End ℂ M)} {x : M} :
    x ∈ good A ↔ FiniteDimensional ℂ (orb A x) := by 
  exact Iff.rfl
