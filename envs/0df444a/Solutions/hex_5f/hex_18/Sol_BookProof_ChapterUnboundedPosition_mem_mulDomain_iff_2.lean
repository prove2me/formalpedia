-- Prove2me | solution 2 for BookProof.ChapterUnboundedPosition.mem_mulDomain_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:23.448856+00:00
-- url     : https://prove2.me/submissions/aa91d02d-5e2a-4fec-aef8-3b6c2f5d0372

-- Generated from ChapterUnboundedPosition.lean — theorem BookProof.ChapterUnboundedPosition.mem_mulDomain_iff
import Mathlib
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterUnboundedPosition


open scoped ENNReal InnerProductSpace


open BookProof.ChapterContinuityUnitaryInfinite (L2Z)
theorem solution (f : ℤ → ℝ) (psi : L2Z) :
    psi ∈ mulDomain f ↔ Memℓp (fun k => (f k : ℂ) * (psi : ℤ → ℂ) k) 2 := by 
  exact Iff.rfl
