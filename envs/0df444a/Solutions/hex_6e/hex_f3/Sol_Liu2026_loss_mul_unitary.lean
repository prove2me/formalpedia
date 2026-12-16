-- Prove2me | solution 1 for Liu2026.loss_mul_unitary
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:25:26.530109+00:00
-- url     : https://prove2.me/submissions/21e0101d-16e9-4afa-b41a-029162dc16ad

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    loss A (Q * U) = loss A Q := by
  have h1 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hU
  have h2 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (Uᴴ * M * U).trace = M.trace := by
    intro M
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have htl : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, tl (Uᴴ * M * U) = Uᴴ * tl M * U := by
    intro M
    unfold tl
    rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]
  have hn : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, nsq (Uᴴ * N * U) = nsq N := by
    intro N
    unfold nsq
    rw [show (Uᴴ * N * U)ᴴ * (Uᴴ * N * U) = Uᴴ * (Nᴴ * N) * U by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, h1, Matrix.one_mul], htr]
  unfold loss
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (Q * U)ᴴ * A j * (Q * U) = Uᴴ * (Qᴴ * A j * Q) * U := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, htl, hn]

end Liu2026

