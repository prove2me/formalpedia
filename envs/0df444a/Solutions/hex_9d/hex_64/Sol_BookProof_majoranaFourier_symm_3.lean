-- Prove2me | solution 3 for BookProof.majoranaFourier_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:44.023852+00:00
-- url     : https://prove2.me/submissions/6036a881-7570-4131-b1c0-56dae6a9dd4b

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold majoranaFourier; try unfold symm; try unfold pauliFourier; first | rfl | ring | abel | norm_num | simp_all | grind)
