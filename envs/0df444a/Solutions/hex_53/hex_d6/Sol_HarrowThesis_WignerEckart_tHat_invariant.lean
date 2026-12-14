-- Prove2me | solution 1 for HarrowThesis.WignerEckart.tHat_invariant
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:20:02.741723+00:00
-- url     : https://prove2.me/submissions/ffd4b51b-fbf0-4aab-935a-f6940f36851e

import Mathlib
import Definitions.hex_d3.hex_b5.Def_QAlgorithms_Papers_Independent_Gap48_P28

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open QAlgorithms.Papers.Independent.Gap48.P28
open scoped Matrix Kronecker

namespace P2M_53d6a507

open QAlgorithms QAlgorithms.Schur

lemma piKron_mul_tensorPermutation {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (σ : Equiv.Perm (Fin n)) :
    piKron n A * tensorPermutation d n σ = tensorPermutation d n σ * piKron n A := by
  ext x y
  simp only [Matrix.mul_apply, piKron, tensorPermutation, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  have hc : ∀ z : Fin n → Fin d, (x = z ∘ σ.symm) ↔ (z = x ∘ σ) := by
    intro z
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  simp_rw [hc]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Function.comp_apply]
  exact (Equiv.prod_comp σ (fun i => A (x i) (y (σ.symm i)))).symm.trans (by simp)

lemma piKron_mul_young {d n : ℕ} (lam : Partition d n) (A : Matrix (Fin d) (Fin d) ℂ) :
    piKron n A * tensorYoungOperator lam = tensorYoungOperator lam * piKron n A := by
  unfold tensorYoungOperator
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    piKron_mul_tensorPermutation]

lemma piKron_mem_schur {d n : ℕ} (lam : Partition d n) (A : Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin n → Fin d)) (hv : v ∈ schurModule lam) :
    Matrix.toEuclideanLin (piKron n A) v ∈ schurModule lam := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨Matrix.toEuclideanLin (piKron n A) w, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.toLpLin_mul_same, piKron_mul_young]

lemma piKron_mul {d n : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    piKron n (A * B) = piKron n A * piKron n B := by
  ext x y
  simp only [piKron, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

lemma piKron_conjTranspose {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    piKron n Aᴴ = (piKron n A)ᴴ := by
  ext x y
  simp [piKron, Matrix.conjTranspose_apply]

lemma piKron_one {d n : ℕ} : piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  simp [piKron, Matrix.one_apply, Finset.prod_boole, funext_iff]

lemma piKron_unitary {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (piKron n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ * piKron n (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [← piKron_conjTranspose, ← piKron_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.UnitaryGroup.star_mul_self, piKron_one]

lemma inner_toEuclideanLin_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (v w : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin M v) (Matrix.toEuclideanLin M w) = inner ℂ v w := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one, LinearMap.id_apply]

lemma polyRep_coe {d n : ℕ} (lam : Partition d n) (A : Matrix (Fin d) (Fin d) ℂ)
    (v : schurModule lam) :
    ((polynomialRepresentation lam A v : schurModule lam) : EuclideanSpace ℂ (Fin n → Fin d)) =
      Matrix.toEuclideanLin (piKron n A) (v : EuclideanSpace ℂ (Fin n → Fin d)) := by
  have hw := piKron_mem_schur lam A v.1 v.2
  show ((schurModule lam).orthogonalProjectionOnto
      (Matrix.toEuclideanLin (piKron n A) (v : EuclideanSpace ℂ (Fin n → Fin d))) :
        EuclideanSpace ℂ (Fin n → Fin d)) = _
  rw [show Matrix.toEuclideanLin (piKron n A) (v : EuclideanSpace ℂ (Fin n → Fin d)) =
      ((⟨_, hw⟩ : schurModule lam) : EuclideanSpace ℂ (Fin n → Fin d)) from rfl,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

lemma polyRep_inner {d n : ℕ} (lam : Partition d n) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (v w : schurModule lam) :
    inner ℂ (polynomialRepresentation lam (U : Matrix (Fin d) (Fin d) ℂ) v)
      (polynomialRepresentation lam (U : Matrix (Fin d) (Fin d) ℂ) w) = inner ℂ v w := by
  rw [Submodule.coe_inner, Submodule.coe_inner, polyRep_coe, polyRep_coe]
  exact inner_toEuclideanLin_of_unitary _ (piKron_unitary U) _ _

lemma irrepMatrix_unitary {d n : ℕ} (lam : Partition d n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ (schurModule lam))
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (irrepMatrix lam b u)ᴴ * irrepMatrix lam b u = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, irrepMatrix, Matrix.one_apply]
  have h1 : ∀ x, star (inner ℂ (b x) (polynomialRepresentation lam
      (u : Matrix (Fin d) (Fin d) ℂ) (b a))) =
      inner ℂ (polynomialRepresentation lam (u : Matrix (Fin d) (Fin d) ℂ) (b a)) (b x) := by
    intro x
    exact inner_conj_symm (𝕜 := ℂ) (polynomialRepresentation lam (u : Matrix (Fin d) (Fin d) ℂ) (b a)) (b x)
  simp_rw [h1]
  rw [b.sum_inner_mul_inner, polyRep_inner, orthonormal_iff_ite.mp b.orthonormal]

end P2M_53d6a507

open P2M_53d6a507 in
theorem solution (d nMu nNu nLambda : ℕ)
    (mu : QAlgorithms.Schur.Partition d nMu)
    (nu : QAlgorithms.Schur.Partition d nNu)
    (lambda : QAlgorithms.Schur.Partition d nLambda)
    {M N L : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (bMu : OrthonormalBasis M ℂ (QAlgorithms.Schur.schurModule mu))
    (bNu : OrthonormalBasis N ℂ (QAlgorithms.Schur.schurModule nu))
    (bLambda : OrthonormalBasis L ℂ (QAlgorithms.Schur.schurModule lambda))
    (t : N → Matrix L M ℂ)
    (hCovariance : ∀ (u : Matrix.unitaryGroup (Fin d) ℂ) (qNu : N),
      irrepMatrix lambda bLambda u * t qNu * (irrepMatrix mu bMu u)ᴴ =
        ∑ qNuNext : N, (irrepMatrix nu bNu u qNuNext qNu) • t qNuNext) :
    (Matrix.of fun (qLambda : L) (p : M × N) => t p.2 qLambda p.1) ∈
      intertwinerSpace (irrepMatrix mu bMu) (irrepMatrix nu bNu)
        (irrepMatrix lambda bLambda) := by
  intro g
  have hU := irrepMatrix_unitary mu bMu g
  have key : ∀ n, irrepMatrix lambda bLambda g * t n =
      ∑ n', irrepMatrix nu bNu g n' n • (t n' * irrepMatrix mu bMu g) := by
    intro n
    have h := congrArg (· * irrepMatrix mu bMu g) (hCovariance g n)
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.sum_mul, Matrix.smul_mul] at h
    exact h
  ext l ⟨m, n⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have := congrFun (congrFun (key n) l) m
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m' _
  ring
