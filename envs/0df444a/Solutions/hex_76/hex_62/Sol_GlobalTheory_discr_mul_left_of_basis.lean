-- Prove2me | solution 1 for GlobalTheory.discr_mul_left_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:44:58.642335+00:00
-- url     : https://prove2.me/submissions/814d17fd-e72c-421b-a50b-c3917ec334df

import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing Polynomial
open scoped TensorProduct
open GlobalTheory
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]
theorem _root_.solution (e : Basis ι R S) (u : S) (v : ι → S) :
    Algebra.discr R (fun i => u * v i) = Algebra.norm R u ^ 2 * Algebra.discr R v  := by
  classical
  let C : Matrix ι ι R := Matrix.of fun i k => e.repr (v i) k
  let N : Matrix ι ι R := Matrix.of fun i k => e.repr (u * e i) k
  have hC : v = Matrix.mulVec (C.map (algebraMap R S)) ⇑e := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, C, Matrix.of_apply]
    conv_lhs => rw [← e.sum_repr (v i)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def]
  have huv : (fun i => u * v i) = Matrix.mulVec ((C * N).map (algebraMap R S)) ⇑e := by
    have hN : (fun i => u * e i) = Matrix.mulVec (N.map (algebraMap R S)) ⇑e := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, N, Matrix.of_apply]
      conv_lhs => rw [← e.sum_repr (u * e i)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Algebra.smul_def]
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, ← hN]
    funext i
    have hvi := congrFun hC i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hvi ⊢
    rw [hvi, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have h2 : Algebra.discr R v = C.det ^ 2 * Algebra.discr R e := by
    calc Algebra.discr R v = Algebra.discr R (Matrix.mulVec (C.map (algebraMap R S)) ⇑e) := congrArg (Algebra.discr R) hC
      _ = C.det ^ 2 * Algebra.discr R e := Algebra.discr_of_matrix_mulVec _ _
  have hNdet : N.det = Algebra.norm R u := by
    rw [Algebra.norm_eq_matrix_det e u, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [N, Algebra.leftMulMatrix_eq_repr_mul]
  calc Algebra.discr R (fun i => u * v i) = Algebra.discr R (Matrix.mulVec ((C * N).map (algebraMap R S)) ⇑e) := congrArg (Algebra.discr R) huv
    _ = (C * N).det ^ 2 * Algebra.discr R e := Algebra.discr_of_matrix_mulVec _ _
    _ = Algebra.norm R u ^ 2 * Algebra.discr R v := by
      rw [h2, Matrix.det_mul, hNdet]; ring

