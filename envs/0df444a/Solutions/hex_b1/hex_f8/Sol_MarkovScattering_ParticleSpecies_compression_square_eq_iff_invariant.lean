-- Prove2me | solution 1 for MarkovScattering.ParticleSpecies.compression_square_eq_iff_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:22:06.429492+00:00
-- url     : https://prove2.me/submissions/99f01b96-1dca-4602-bc8e-9ccda1ee605f

import Theorems.hex_29.hex_2c.Thm_MarkovScattering_ParticleSpecies_compression_square_gap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
open Matrix
open scoped Matrix ComplexOrder

variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

open MarkovScattering.ParticleSpecies in
theorem solution (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (hT : T.IsHermitian) :
    Eᴴ * (T * T) * E = (Eᴴ * T * E) * (Eᴴ * T * E) ↔
      T * E = E * (Eᴴ * T * E) := by
  rw [← sub_eq_zero, compression_square_gap E T hE hT, Matrix.conjTranspose_mul_self_eq_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero]
  simp only [Matrix.mul_assoc]
