-- Prove2me | solution 2 for BookProof.NavierStokesFlow.mem_finiteModes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:16.53169+00:00
-- url     : https://prove2.me/submissions/8cf9893d-0887-44c1-924c-db81fc71cfbe

-- Generated from ChapterNavierStokesEsa.lean — theorem BookProof.NavierStokesFlow.mem_finiteModes
import Mathlib
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.NavierStokesFlow








open scoped Matrix



variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

















variable {ι : Type*}









open BookProof.ChapterContinuityUnitaryInfinite
theorem solution {f : L2Z} :
    f ∈ finiteModes ↔ (Function.support ((f : ℤ → ℂ))).Finite := by 
  exact Iff.rfl
