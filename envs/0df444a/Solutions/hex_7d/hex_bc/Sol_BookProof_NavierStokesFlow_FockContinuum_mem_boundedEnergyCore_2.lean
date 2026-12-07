-- Prove2me | solution 2 for BookProof.NavierStokesFlow.FockContinuum.mem_boundedEnergyCore
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:31.806477+00:00
-- url     : https://prove2.me/submissions/8cd5ca86-9ed2-41d2-904f-d78908ba4728

-- Generated from ChapterNavierStokesFockContinuum.lean — theorem BookProof.NavierStokesFlow.FockContinuum.mem_boundedEnergyCore
import Mathlib
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockContinuum


open MeasureTheory



open FullEsa

variable {X : Type*} [MeasurableSpace X]
theorem solution {μ : Measure X} {g : X → ℝ} {f : Lp ℂ 2 μ} :
    f ∈ boundedEnergyCore μ g ↔ ∃ n : ℕ, ∀ᵐ x ∂μ, ¬ (|g x| ≤ (n : ℝ)) → (f : X → ℂ) x = 0 := by 
  exact Iff.rfl
