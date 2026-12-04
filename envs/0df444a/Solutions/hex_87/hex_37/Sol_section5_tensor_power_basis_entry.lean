-- Prove2me | solution 1 for section5_tensor_power_basis_entry
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:24:20.538493+00:00
-- url     : https://prove2.me/submissions/a660e78d-7e66-448e-9802-44e2790a1cf8

import Mathlib
import Definitions.hex_72.hex_7f.Def_Section5Verified_Section5HermiteTransfer

set_option autoImplicit false
set_option maxHeartbeats 650000

private lemma reindex_basis {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (i : I) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (EuclideanSpace.basisFun I ℂ i) =
      EuclideanSpace.basisFun J ℂ (e i) := by
  classical
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.piLpCongrLeft_single]

private lemma tensor_matrix_entry {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J)
    (B : EuclideanSpace ℂ K →L[ℂ] EuclideanSpace ℂ L) (i : I) (k : K) (j : J) (l : L) :
    section5_tensor_matrix A B (EuclideanSpace.basisFun (I×K) ℂ (i,k)) (j,l) =
      A (EuclideanSpace.basisFun I ℂ i) j * B (EuclideanSpace.basisFun K ℂ k) l := by
  classical
  let bi := EuclideanSpace.basisFun I ℂ
  let bk := EuclideanSpace.basisFun K ℂ
  let bj := EuclideanSpace.basisFun J ℂ
  let bl := EuclideanSpace.basisFun L ℂ
  change (bj.tensorProduct bl).repr (TensorProduct.mapL A B
    ((bi.tensorProduct bk).repr.symm (EuclideanSpace.basisFun (I×K) ℂ (i,k)))) (j,l) = _
  rw [EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single,
    OrthonormalBasis.tensorProduct_apply,TensorProduct.mapL_tmul,
    OrthonormalBasis.tensorProduct_repr_tmul_apply]
  simpa only [bi,bk,bj,bl,EuclideanSpace.basisFun_repr] using
    mul_comm (B (bk k) l) (A (bi i) j)

theorem solution {I J : Type*} [Fintype I] [Fintype J]
    (A : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J) (n : ℕ)
    (x : Fin n → I) (y : Fin n → J) :
    section5_tensor_power A n (EuclideanSpace.basisFun (Fin n → I) ℂ x) y =
      ∏ j : Fin n, A (EuclideanSpace.basisFun I ℂ (x j)) (y j) := by
  classical
  induction n with
  | zero =>
    let e := section5_empty_tuple_equiv I J
    change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (EuclideanSpace.basisFun (Fin 0 → I) ℂ x) y = _
    rw [reindex_basis,EuclideanSpace.basisFun_apply]
    have he : e x = y := Subsingleton.elim _ _
    simp [he]
  | succ n ih =>
    let e := section5_tuple_cons_equiv I n
    let f := section5_tuple_cons_equiv J n
    change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm
      (section5_tensor_matrix A (section5_tensor_power A n)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (EuclideanSpace.basisFun _ ℂ x))) y = _
    rw [reindex_basis]
    change section5_tensor_matrix A (section5_tensor_power A n)
      (EuclideanSpace.basisFun _ ℂ (x 0, Fin.tail x)) (y 0,Fin.tail y) = _
    rw [tensor_matrix_entry,ih,Fin.prod_univ_succ]
    rfl
