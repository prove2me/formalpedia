-- Prove2me | solution 1 for HKOT23.FiniteSampler.balanced_moment_representation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:35.75411+00:00
-- url     : https://prove2.me/submissions/90b1463a-85d8-4d6a-b0a9-ad27b0125ad6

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


private theorem tensor_multiplicative {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (A B : Fin k → Matrix I I ℂ) :
    tensorEntries (fun i => A i*B i) = tensorEntries A*tensorEntries B := by
  induction k with
  | zero =>
    have H (X : Fin 0 → Matrix I I ℂ) : tensorEntries X = 1 := by
      ext i j
      simp [tensorEntries,Matrix.one_apply,Subsingleton.elim i j]
    simp only [H,mul_one]
  | succ k ih =>
    rw [tensor_cons A,tensor_cons B,tensor_cons (fun i => A i*B i)]
    let e := Fin.consEquiv (fun _ : Fin (k+1) => I)
    change Matrix.reindexRingEquiv ℂ e _ = Matrix.reindexRingEquiv ℂ e _ * Matrix.reindexRingEquiv ℂ e _
    rw [← map_mul,← Matrix.mul_kronecker_mul,← ih]

private theorem tensor_ident {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) :
    tensorEntries (fun _ : Fin k => (1 : Matrix I I ℂ)) = 1 := by
  induction k with
  | zero =>
    ext i j
    simp [tensorEntries,Matrix.one_apply,Subsingleton.elim i j]
  | succ k ih =>
    rw [tensor_cons]
    rw [ih,Matrix.one_kronecker_one]
    exact (Matrix.reindexRingEquiv ℂ (Fin.consEquiv (fun _ : Fin (k+1) => I))).map_one

private theorem tensor_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (A : Fin k → Matrix I I ℂ) :
    (tensorEntries A)ᴴ = tensorEntries (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensorEntries,Matrix.conjTranspose_apply,star_prod]

private noncomputable def conjMat {I : Type*} (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => star (A i j)

private theorem conjMat_mul {I : Type*} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    conjMat (A*B) = conjMat A*conjMat B := by
  ext i j
  simp [conjMat,Matrix.mul_apply,star_sum,star_mul,mul_comm]

private theorem conjMat_one {I : Type*} [DecidableEq I] :
    conjMat (1 : Matrix I I ℂ) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [conjMat,Matrix.one_apply,h]

private theorem conjMat_adj {I : Type*} (A : Matrix I I ℂ) : conjMat Aᴴ = (conjMat A)ᴴ := by
  ext i j
  simp [conjMat,Matrix.conjTranspose_apply]

open HKOT23

private theorem moment_tensor_identity (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    let I := Fin d × Fin d
    let e : I × (Fin k → I) ≃ MomentIndex d k :=
      (Equiv.refl I).prodCongr (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin d) (fun _ => Fin d))
    let f : (Fin (k+1) → I) ≃ MomentIndex d k := (Fin.consEquiv (fun _ : Fin (k+1) => I)).symm.trans e
    tpeMomentMatrix (k:=k) A = Matrix.reindex f f (tensorEntries (fun _ => A ⊗ₖ conjMat A)) := by
  intro I e f
  ext x y
  simp [tpeMomentMatrix,tensorEntries,f,e,Fin.consEquiv,Matrix.reindex,Matrix.submatrix,
    Fin.prod_univ_succ,Matrix.kronecker,Matrix.kroneckerMap_apply,conjMat]

private theorem moment_one (d k : ℕ) : tpeMomentMatrix (k:=k) (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simp only [moment_tensor_identity,conjMat_one,one_kronecker_one,tensor_ident]
  let I := Fin d × Fin d
  let e : I × (Fin k → I) ≃ MomentIndex d k :=
    (Equiv.refl I).prodCongr (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin d) (fun _ => Fin d))
  let f : (Fin (k+1) → I) ≃ MomentIndex d k := (Fin.consEquiv (fun _ : Fin (k+1) => I)).symm.trans e
  change Matrix.reindexRingEquiv ℂ f 1 = 1
  exact (Matrix.reindexRingEquiv ℂ f).map_one

private theorem moment_mul (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    tpeMomentMatrix (k:=k) (A*B) = tpeMomentMatrix (k:=k) A * tpeMomentMatrix (k:=k) B := by
  simp only [moment_tensor_identity,conjMat_mul,Matrix.mul_kronecker_mul,tensor_multiplicative]
  exact (Matrix.reindexRingEquiv ℂ _).map_mul _ _

private theorem moment_adj (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    tpeMomentMatrix (k:=k) Aᴴ = (tpeMomentMatrix (k:=k) A)ᴴ := by
  simp only [moment_tensor_identity,conjMat_adj,← Matrix.conjTranspose_kronecker,tensor_conjTranspose]
  rw [← tensor_conjTranspose]
  ext i j
  rfl

theorem solution (d k : ℕ) :
    ∃ T : (Matrix.unitaryGroup (Fin d) ℂ) →*
         Matrix.unitaryGroup (MomentIndex d k) ℂ,
      Continuous T ∧ ∀ U, (T U).val = tpeMomentMatrix (k:=k) U.val := by
  let T : (Matrix.unitaryGroup (Fin d) ℂ) →* Matrix.unitaryGroup (MomentIndex d k) ℂ :=
    { toFun := fun U => ⟨tpeMomentMatrix (k:=k) U.val, by
        rw [Matrix.mem_unitaryGroup_iff]
        change tpeMomentMatrix U.val * (tpeMomentMatrix (k:=k) U.val)ᴴ = _
        have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
        rw [← moment_adj,← moment_mul,hU,moment_one]⟩
      map_one' := Subtype.ext (moment_one d k)
      map_mul' := fun U V => Subtype.ext (moment_mul d k U.val V.val) }
  refine ⟨T, continuous_induced_rng.mpr ?_,fun _ => rfl⟩
  apply continuous_matrix
  intro i j
  change Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => tpeMomentMatrix U.val i j)
  have hc (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => U.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  change Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
    (U.val i.1.1 j.1.1 * star (U.val i.1.2 j.1.2)) *
      ∏ q, U.val (i.2.1 q) (j.2.1 q) * star (U.val (i.2.2 q) (j.2.2 q)))
  exact (hc _ _ |>.mul (hc _ _).star).mul
    (continuous_finset_prod _ (fun q _ => (hc _ _).mul ((hc _ _).star)))
