-- Prove2me | solution 1 for AirrW2NonnegSpectra.sym_ray_threshold_ge_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:55:20.72031+00:00
-- url     : https://prove2.me/submissions/c9d56e42-6815-43bc-9475-cc97b219ac89
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra
import Theorems.hex_09.hex_15.Thm_NnsRay5_gram_decomp
import Theorems.hex_cf.hex_79.Thm_NnsRay5_planar_vectors_ge_one

set_option autoImplicit false
open Matrix Polynomial Finset
open AirrW2NonnegSpectra
theorem solution (t : ℝ) (ht : t < 1) :
    ¬ ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSymNonnegMatrix A ∧ HasSpectrum A (ray5 t) := by
  rintro ⟨A, ⟨hnn, hsym⟩, hspec⟩
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C (3 + t)) * (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C (-2)) ^ 3 := by
    rw [hspec]
    unfold ray5
    simp [Fin.prod_univ_succ]
    ring
  have htr : A.trace = t := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, hchar]
    have : (Polynomial.X - Polynomial.C (3 + t)) * (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C (-2)) ^ 3
        = Polynomial.X ^ 5 - Polynomial.C t * Polynomial.X ^ 4 + Polynomial.C (-15-3*t) * Polynomial.X ^ 3
          + Polynomial.C (-10+6*t) * Polynomial.X ^ 2 + Polynomial.C (60+28*t) * Polynomial.X + Polynomial.C (72+24*t) := by
      simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, map_one]
      ring
    rw [this]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have ht0 : 0 ≤ t := by
    rw [← htr, Matrix.trace]
    exact Finset.sum_nonneg fun i _ => hnn i i
  obtain ⟨a, c, h1, h2, h3, hA⟩ := NnsRay5.gram_decomp t ht0 A hsym hchar
  have := NnsRay5.planar_vectors_ge_one t ht0 a c h1 h2 h3
    (fun i j hij => by
      have := hA i j
      rw [if_neg hij] at this
      have := hnn i j
      linarith)
    (fun i => by
      have := hA i i
      rw [if_pos rfl] at this
      have h2 := hnn i i
      rw [pow_two, pow_two]
      linarith)
  linarith
