-- Prove2me | solution 2 for BookProof.majoranaFourier_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:12:13.571498+00:00
-- url     : https://prove2.me/submissions/d5da3175-b153-4730-b2b9-2ac91c882844

-- Generated from ChapterA4.lean — theorem BookProof.majoranaFourier_symm
import Mathlib
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof



open MeasureTheory




variable {R E E' : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [Module R E] [Module R E']

variable (E F : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
theorem solution
    (Θ : (Lp F 2 (volume : Measure E)) ≃ₗᵢ[ℝ] P) :
    (majoranaFourier E F Θ).symm = conjugateₗᵢ Θ (pauliFourier E F).symm := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
