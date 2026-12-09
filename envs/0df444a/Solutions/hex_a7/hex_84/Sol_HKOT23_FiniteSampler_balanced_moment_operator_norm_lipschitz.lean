-- Prove2me | solution 1 for HKOT23.FiniteSampler.balanced_moment_operator_norm_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:25:56.723901+00:00
-- url     : https://prove2.me/submissions/1fa658a8-ad26-4c77-863e-0084c174d6a2

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Kronecker

private theorem kright {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) : ‖A ⊗ₖ (1 : Matrix J J ℂ)‖ ≤ ‖A‖ := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply opNorm_le_bound _ (norm_nonneg A)
  intro x
  let slice (j : J) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => x (i,j))
  let T : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have E (i : I) (j : J) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix J J ℂ)) x).ofLp (i,j) = (T (slice j)).ofLp i := by
    change (∑ q : I × J, (A ⊗ₖ (1 : Matrix J J ℂ)) (i,j) q * x q) =
      ∑ i', A i i' * x (i',j)
    rw [Fintype.sum_prod_type]
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul]
  have H (j : J) : ‖T (slice j)‖ ≤ ‖A‖*‖slice j‖ :=
    (T.le_opNorm _).trans_eq (by rw [Matrix.l2_opNorm_toEuclideanCLM])
  have sqL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix J J ℂ)) x‖^2 =
      ∑ j : J, ‖T (slice j)‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,E]
    exact Finset.sum_comm
  have sqR : ‖x‖^2 = ∑ j : J, ‖slice j‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,slice]
    exact Finset.sum_comm
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sqL,mul_pow,sqR,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (H j) 2).trans_eq (mul_pow ..))

private theorem kleft {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : Matrix J J ℂ) : ‖(1 : Matrix I I ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply opNorm_le_bound _ (norm_nonneg B)
  intro x
  let slice (i : I) : EuclideanSpace ℂ J := WithLp.toLp 2 (fun j => x (i,j))
  let T : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J := Matrix.toEuclideanCLM (𝕜 := ℂ) B
  have E (i : I) (j : J) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix I I ℂ) ⊗ₖ B) x).ofLp (i,j) = (T (slice i)).ofLp j := by
    change (∑ q : I × J, ((1 : Matrix I I ℂ) ⊗ₖ B) (i,j) q * x q) =
      ∑ j', B j j' * x (i,j')
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul]
  have H (i : I) : ‖T (slice i)‖ ≤ ‖B‖*‖slice i‖ :=
    (T.le_opNorm _).trans_eq (by rw [Matrix.l2_opNorm_toEuclideanCLM])
  have sqL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix I I ℂ) ⊗ₖ B) x‖^2 =
      ∑ i : I, ‖T (slice i)‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,E]
  have sqR : ‖x‖^2 = ∑ i : I, ‖slice i‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,slice]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sqL,mul_pow,sqR,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (H j) 2).trans_eq (mul_pow ..))

private theorem kronecker_op_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖*‖B‖ := by
  have E : (A ⊗ₖ (1 : Matrix J J ℂ))*((1 : Matrix I I ℂ) ⊗ₖ B) = A ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul,mul_one,one_mul]
  rw [← E]
  exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul (kright A) (kleft B) (norm_nonneg _) (norm_nonneg _))

private noncomputable def reindexStar {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with map_star' := fun _ => rfl, map_smul' := fun _ _ => rfl }

private theorem norm_reindex_star {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (A : Matrix I I ℂ) : ‖Matrix.reindex e e A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (reindexStar e) A

private noncomputable def tensorEntries {I : Type*} {n : ℕ} (A : Fin n → Matrix I I ℂ) :
    Matrix (Fin n → I) (Fin n → I) ℂ := fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_cons {I : Type*} {n : ℕ} (A : Fin (n+1) → Matrix I I ℂ) :
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    tensorEntries A = Matrix.reindex e e (A 0 ⊗ₖ tensorEntries (fun i => A i.succ)) := by
  intro e
  ext x y
  simp [tensorEntries,Fin.prod_univ_succ,Matrix.reindex,Matrix.submatrix,Matrix.kronecker,Matrix.kroneckerMap_apply,e,Fin.consEquiv,Fin.tail]

private theorem tensor_norm {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (A : Fin n → Matrix I I ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) : ‖tensorEntries A‖ ≤ 1 := by
  induction n with
  | zero =>
    have H : tensorEntries A = 1 := by
      ext i j
      simp [tensorEntries, Matrix.one_apply, Subsingleton.elim i j]
    rw [H]
    letI : Nonempty (Fin 0 → I) := ⟨fun i => Fin.elim0 i⟩
    simp
  | succ n ih =>
    rw [tensor_cons,norm_reindex_star]
    exact (kronecker_op_bound _ _).trans (by
      have E := mul_le_mul (hA 0) (ih (fun i => A i.succ) (fun i => hA i.succ))
        (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using E)

private theorem tensor_moment_norm {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (A B : Fin n → Matrix I I ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖Matrix.of (fun x y : Fin n → I => (∏ i, A i (x i) (y i)) - ∏ i, B i (x i) (y i))‖ ≤ ∑ i, ‖A i-B i‖ := by
  change ‖tensorEntries A-tensorEntries B‖ ≤ _
  induction n with
  | zero =>
    have H : tensorEntries A = tensorEntries B := by ext i j; simp [tensorEntries]
    simp [H]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    let T := tensorEntries (fun i : Fin n => A i.succ)
    let U := tensorEntries (fun i : Fin n => B i.succ)
    have hT : ‖T‖ ≤ 1 := tensor_norm n _ (fun i => hA i.succ)
    have E : A 0 ⊗ₖ T - B 0 ⊗ₖ U =
        (A 0-B 0) ⊗ₖ T + B 0 ⊗ₖ (T-U) := by
      ext i j
      simp [Matrix.kronecker,Matrix.kroneckerMap_apply]; ring
    rw [tensor_cons A,tensor_cons B]
    change ‖reindexStar e (A 0 ⊗ₖ T) - reindexStar e (B 0 ⊗ₖ U)‖ ≤ _
    rw [← map_sub,StarAlgEquiv.norm_map,E,Fin.sum_univ_succ]
    calc
      _ ≤ ‖(A 0-B 0) ⊗ₖ T‖ + ‖B 0 ⊗ₖ (T-U)‖ := norm_add_le _ _
      _ ≤ ‖A 0-B 0‖ + ‖T-U‖ := by
        apply add_le_add
        · exact (kronecker_op_bound _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
        · exact (kronecker_op_bound _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hB 0))
      _ ≤ _ := add_le_add le_rfl (ih _ _ (fun i => hA i.succ) (fun i => hB i.succ))

private def vectorConj {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) :
    EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => star (v i))

private theorem norm_vectorConj {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) :
    ‖vectorConj v‖ = ‖v‖ := by
  simp [PiLp.norm_eq_of_L2,vectorConj]

private theorem matrix_conj_oper {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) (Matrix.of fun i j => star (M i j))) v =
      vectorConj (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) M (vectorConj v)) := by
  apply WithLp.ofLp_injective
  funext i
  change (∑ j, star (M i j)*v j) = star (∑ j, M i j*star (v j))
  simp [map_sum,map_mul]

private theorem conjugate_norm_le {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    ‖Matrix.of (fun i j => star (M i j))‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [matrix_conj_oper,norm_vectorConj,← norm_vectorConj x]
  exact ContinuousLinearMap.le_opNorm _ _

private theorem conjugate_norm {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    ‖Matrix.of (fun i j => star (M i j))‖ = ‖M‖ := by
  refine le_antisymm (conjugate_norm_le M) ?_
  have E : Matrix.of (fun i j => M i j) = M := by ext i j; rfl
  simpa only [Matrix.of_apply,star_star,E] using conjugate_norm_le (Matrix.of (fun i j => star (M i j)))

open HKOT23

private noncomputable def conjMat {I : Type*} (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of (fun i j => star (A i j))

private theorem balanced_pair_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖A ⊗ₖ conjMat A - B ⊗ₖ conjMat B‖ ≤ 2*‖A-B‖ := by
  have E : A ⊗ₖ conjMat A - B ⊗ₖ conjMat B =
      (A-B) ⊗ₖ conjMat A + B ⊗ₖ conjMat (A-B) := by
    ext x y
    simp [conjMat,Matrix.kronecker,Matrix.kroneckerMap_apply,map_sub]
    ring
  have N (A : Matrix I I ℂ) : ‖conjMat A‖ = ‖A‖ := conjugate_norm A
  rw [E]
  calc
    _ ≤ ‖(A-B) ⊗ₖ conjMat A‖ + ‖B ⊗ₖ conjMat (A-B)‖ := norm_add_le _ _
    _ ≤ ‖A-B‖*‖A‖+‖B‖*‖A-B‖ := by
      exact add_le_add (by simpa only [N] using kronecker_op_bound (A-B) (conjMat A))
        (by simpa only [N] using kronecker_op_bound B (conjMat (A-B)))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ha (norm_nonneg (A-B))
      have h' := mul_le_mul_of_nonneg_right hb (norm_nonneg (A-B))
      linarith

theorem solution (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖tpeMomentMatrix (k:=k) A - tpeMomentMatrix (k:=k) B‖ ≤ 2*(k+1:ℕ)*‖A-B‖ := by
  let I := Fin d × Fin d
  let e : I × (Fin k → I) ≃ MomentIndex d k :=
    (Equiv.refl I).prodCongr (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin d) (fun _ => Fin d))
  let f : (Fin (k+1) → I) ≃ MomentIndex d k := (Fin.consEquiv (fun _ : Fin (k+1) => I)).symm.trans e
  let T (M : Matrix (Fin d) (Fin d) ℂ) : Fin (k+1) → Matrix I I ℂ := fun _ => M ⊗ₖ conjMat M
  have hT (M : Matrix (Fin d) (Fin d) ℂ) (hM : ‖M‖ ≤ 1) : ∀ i, ‖T M i‖ ≤ 1 := by
    intro i
    exact (kronecker_op_bound _ _).trans (by
      change ‖M‖*‖conjMat M‖ ≤ 1
      rw [show ‖conjMat M‖ = ‖M‖ from conjugate_norm M]
      exact (mul_le_mul hM hM (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have E (M : Matrix (Fin d) (Fin d) ℂ) :
      tpeMomentMatrix (k:=k) M = Matrix.reindex f f (tensorEntries (T M)) := by
    ext x y
    simp [tpeMomentMatrix,tensorEntries,f,e,T,Fin.consEquiv,Matrix.reindex,Matrix.submatrix,
      Fin.prod_univ_succ,Matrix.kronecker,Matrix.kroneckerMap_apply,conjMat]
  rw [E A,E B]
  change ‖reindexStar f (tensorEntries (T A)) - reindexStar f (tensorEntries (T B))‖ ≤ _
  rw [← map_sub,StarAlgEquiv.norm_map]
  have H := tensor_moment_norm (k+1) (T A) (T B) (hT A ha) (hT B hb)
  change ‖tensorEntries (T A) - tensorEntries (T B)‖ ≤ _ at H
  refine H.trans ?_
  calc
    _ ≤ ∑ _ : Fin (k+1), 2*‖A-B‖ := Finset.sum_le_sum (fun _ _ => balanced_pair_bound A B ha hb)
    _ = _ := by simp; ring
