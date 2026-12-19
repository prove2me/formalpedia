-- Prove2me | solution 1 for QuadraticPST.first_layer
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:53:35.543428+00:00
-- url     : https://prove2.me/submissions/6d5c3362-aa5a-477b-b0c3-00b16d3f287d

import Mathlib
import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
variable {d t : ℕ}


theorem solution {b : Bool} (ht : 0 < t) (h : Realizes G u v d t b) :
    (univ.filter (fun x => G.dist u x = 1)).card = t^2*d := by
  classical
  obtain ⟨r, S, hu, _, _, hs, orth, he, _⟩ := h
  let A := G.adjMatrix ℝ
  let B := (t:ℝ) • J d
  have vanish (x : V) (hx : x ≠ u) : S x 0 = 0 :=
    hs x 0 (fun eq => hx ((hu x).mp (by rw [eq]; rfl)))
  have norm : S u 0 * S u 0 = 1 := by
    have h := congrArg (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ => M 0 0) orth
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] at h
    rw [sum_eq_single u] at h
    · exact h
    · intro x _ hx; rw [vanish x hx, zero_mul]
    · simp
  have col (x : V) : (A*S) x 0 = A x u * S u 0 := by
    rw [Matrix.mul_apply, sum_eq_single u]
    · intro y _ hy; rw [vanish y hy, mul_zero]
    · simp
  have gram : (A*S)ᵀ * (A*S) = Bᵀ*B := by
    change A*S = S*B at he
    rw [he, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ Sᵀ S, orth, Matrix.mul_one]
  have right : (Bᵀ*B) 0 0 = (t:ℝ)^2*d := by
    rw [Matrix.mul_apply]
    by_cases hd : d = 0
    · subst d; simp [B, QuadraticPST.J, Fin.sum_univ_succ]
    let j : Fin (d+1) := ⟨1,by omega⟩
    rw [Finset.sum_eq_single j]
    · have hJ : J d j 0 = Real.sqrt d := by
        simp [QuadraticPST.J,j]
      simp only [transpose_apply, B, Matrix.smul_apply, smul_eq_mul, hJ]
      rw [mul_mul_mul_comm, ← sq, ← sq, Real.sq_sqrt (by positivity)]
    · intro i _ hi
      have hne : 1 ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [B,QuadraticPST.J,hne]
    · simp
  have aux : ((univ.filter (fun x => G.dist u x = 1)).card : ℝ) = (t:ℝ)^2*d := by
    rw [← right, ← gram, Matrix.mul_apply]
    rw [← Finset.sum_boole]
    apply sum_congr rfl
    intro x _
    rw [transpose_apply, col, mul_mul_mul_comm, norm, mul_one]
    by_cases hxu : G.Adj x u
    · simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.dist_eq_one_iff_adj, hxu, hxu.symm]
    · have hux : ¬ G.Adj u x := fun h => hxu h.symm
      simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.dist_eq_one_iff_adj, hxu, hux]
  exact_mod_cast aux
