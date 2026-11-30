-- Prove2me | solution 1 for MixedCloning.Optimal.q_isometry_natural
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:37.210926+00:00
-- url     : https://prove2.me/submissions/184e1c97-4dcc-4bdf-b188-3f23e3b980ee

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

namespace SWA

open WithLp

/-! ### Rectangular cell tensors -/

def ctR (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Cell L → Fin m) (Cell L → Fin n) ℂ := fun i j => ∏ c, X (i c) (j c)

theorem cellTensor_eq (L : YoungDiagram) {d : ℕ} (A : Op (Fin d)) :
    cellTensor L A = ctR L A := rfl

theorem ctR_mul (L : YoungDiagram) {k m n : ℕ} (X : Matrix (Fin k) (Fin m) ℂ)
    (Y : Matrix (Fin m) (Fin n) ℂ) : ctR L (X * Y) = ctR L X * ctR L Y := by
  ext x y
  simp only [ctR, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem ctR_one (L : YoungDiagram) {d : ℕ} : ctR L (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  simp only [ctR, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem ctR_conjTranspose (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ctR L Xᴴ = (ctR L X)ᴴ := by
  ext i j
  simp only [ctR, Matrix.conjTranspose_apply, star_prod]

theorem ctR_continuous (L : YoungDiagram) {m n : ℕ} :
    Continuous (fun X : Matrix (Fin m) (Fin n) ℂ => ctR L X) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_finsetProd _ fun c _ => (continuous_apply _).comp (continuous_apply _)

theorem cp_mul_ctR (L : YoungDiagram) {m n : ℕ} (p : Equiv.Perm (Cell L))
    (X : Matrix (Fin m) (Fin n) ℂ) :
    cellPermutation L m p * ctR L X = ctR L X * cellPermutation L n p := by
  ext y x
  simp only [Matrix.mul_apply, cellPermutation, ctR]
  rw [Fintype.sum_eq_single (y ∘ p) (fun b hb => by
        have hne : ¬ (y = b ∘ ⇑p.symm) := by
          rintro rfl; exact hb (by ext i; simp)
        simp [hne]),
      Fintype.sum_eq_single (x ∘ p.symm) (fun b hb => by simp [hb])]
  have h1 : y = (y ∘ p) ∘ ⇑p.symm := by ext i; simp
  rw [if_pos h1, if_pos rfl, one_mul, mul_one]
  refine Eq.trans ?_ (Equiv.prod_comp p (fun i => X (y i) ((x ∘ p.symm) i)))
  simp

theorem young_mul_ctR (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    youngOperator L m * ctR L X = ctR L X * youngOperator L n := by
  simp only [youngOperator, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    cp_mul_ctR]

theorem ctR_mem (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    {v : EuclideanSpace ℂ (Cell L → Fin n)} (hv : v ∈ schurModule L n) :
    Matrix.toEuclideanLin (ctR L X) v ∈ schurModule L m := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨Matrix.toEuclideanLin (ctR L X) u, ?_⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, young_mul_ctR]

/-! ### Orthonormal-basis matrices -/

section OB
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {W : Submodule ℂ (EuclideanSpace ℂ ι)}

def Bm (b : OrthonormalBasis κ ℂ W) : Matrix ι κ ℂ :=
  fun k j => ofLp (b j : EuclideanSpace ℂ ι) k

theorem inner_eq (x y : EuclideanSpace ℂ ι) :
    inner ℂ x y = ∑ k, star (ofLp x k) * ofLp y k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

theorem BmH_Bm (b : OrthonormalBasis κ ℂ W) : (Bm b)ᴴ * Bm b = 1 := by
  ext i j
  have h := b.orthonormal
  rw [orthonormal_iff_ite] at h
  have h2 := h i j
  rw [Submodule.coe_inner, inner_eq] at h2
  rw [Matrix.one_apply, ← h2]
  simp [Bm, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem proj_col {o : Type} [Fintype o] (b : OrthonormalBasis κ ℂ W) (M : Matrix ι o ℂ)
    (hM : ∀ j, toLp 2 (fun k => M k j) ∈ W) : Bm b * ((Bm b)ᴴ * M) = M := by
  ext k j
  have h := b.sum_repr' ⟨_, hM j⟩
  have h2 := congrArg (fun x : W => ofLp (x : EuclideanSpace ℂ ι) k) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, inner_eq] at h2
  rw [← h2]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp [RCLike.star_def]
  ring

end OB

/-! ### q as a compression -/

theorem q_eq (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) (A : Op (Fin d)) :
    q L b A = (Bm b)ᴴ * cellTensor L A * Bm b := by
  ext i j
  rw [q, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
  simp only [polynomialRepresentation, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_eq, Matrix.toLpLin_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- columns of `ctR X * Bm c` lie in the Schur module. -/
theorem col_mem (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (c : SchurBasis L n) (j : SchurIndex L n) :
    toLp 2 (fun k => (ctR L X * Bm c) k j) ∈ schurModule L m := by
  have := ctR_mem L X (c j).2
  convert this using 1
  rw [Matrix.toLpLin_apply]
  congr 1

theorem proj_ctR (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (b : SchurBasis L m) (c : SchurBasis L n) :
    Bm b * ((Bm b)ᴴ * (ctR L X * Bm c)) = ctR L X * Bm c :=
  proj_col b _ (col_mem L X c)

theorem q_mul (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) (A B : Op (Fin d)) :
    q L b (A * B) = q L b A * q L b B := by
  rw [q_eq, q_eq, q_eq, cellTensor_eq, cellTensor_eq, cellTensor_eq, ctR_mul]
  have h := proj_ctR L B b b
  calc _ = (Bm b)ᴴ * (ctR L A * (ctR L B * Bm b)) := by simp only [Matrix.mul_assoc]
    _ = (Bm b)ᴴ * (ctR L A * (Bm b * ((Bm b)ᴴ * (ctR L B * Bm b)))) := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem q_one (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) : q L b 1 = 1 := by
  rw [q_eq, cellTensor_eq, ctR_one, Matrix.mul_one, BmH_Bm]

theorem q_adj (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) (A : Op (Fin d)) :
    q L b Aᴴ = (q L b A)ᴴ := by
  rw [q_eq, q_eq, cellTensor_eq, cellTensor_eq, ctR_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem q_cont (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) :
    Continuous (fun A : Op (Fin d) => q L b A) := by
  have : (fun A : Op (Fin d) => q L b A) = fun A => (Bm b)ᴴ * ctR L A * Bm b :=
    funext fun A => q_eq L b A
  rw [this]
  exact (continuous_const.matrix_mul (ctR_continuous L)).matrix_mul continuous_const

theorem q_hom' (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) :
    (∀ A B : Op (Fin d), q L b (A * B) = q L b A * q L b B) ∧ q L b 1 = 1 ∧
    (∀ A : Op (Fin d), q L b Aᴴ = (q L b A)ᴴ) ∧ Continuous (fun A : Op (Fin d) => q L b A) :=
  ⟨q_mul L b, q_one L b, q_adj L b, q_cont L b⟩

theorem q_isometry_natural' (L : YoungDiagram) (D r : ℕ) (b : SchurBasis L D) (c : SchurBasis L r)
    (J : Matrix (Fin D) (Fin r) ℂ) (hJ : Jᴴ * J = 1) :
    ∃ K : Matrix (SchurIndex L D) (SchurIndex L r) ℂ, Kᴴ * K = 1 ∧ K * Kᴴ = q L b (J * Jᴴ) ∧
      ∀ (A : Op (Fin r)) (B : Op (Fin D)), B * J = J * A → q L b B * K = K * q L c A := by
  refine ⟨(Bm b)ᴴ * ctR L J * Bm c, ?_, ?_, ?_⟩
  · calc _ = (Bm c)ᴴ * ((ctR L J)ᴴ * (Bm b * ((Bm b)ᴴ * (ctR L J * Bm c)))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (Bm c)ᴴ * (ctR L (Jᴴ * J) * Bm c) := by
          rw [proj_ctR L J b c, ← ctR_conjTranspose, ctR_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hJ, ctR_one, Matrix.one_mul, BmH_Bm]
  · calc _ = (Bm b)ᴴ * (ctR L J * (Bm c * ((Bm c)ᴴ * (ctR L Jᴴ * Bm b)))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc, ctR_conjTranspose]
      _ = (Bm b)ᴴ * ctR L (J * Jᴴ) * Bm b := by
          rw [proj_ctR L Jᴴ c b, ctR_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [q_eq, cellTensor_eq]
  · intro A B hBA
    rw [q_eq, q_eq, cellTensor_eq, cellTensor_eq]
    calc _ = (Bm b)ᴴ * (ctR L B * (Bm b * ((Bm b)ᴴ * (ctR L J * Bm c)))) := by
          simp only [Matrix.mul_assoc]
      _ = (Bm b)ᴴ * (ctR L (B * J) * Bm c) := by
          rw [proj_ctR L J b c, ctR_mul]; simp only [Matrix.mul_assoc]
      _ = (Bm b)ᴴ * (ctR L J * (Bm c * ((Bm c)ᴴ * (ctR L A * Bm c)))) := by
          rw [proj_ctR L A c c, hBA, ctR_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

end SWA

end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (L : YoungDiagram) (D r : ℕ) (b : SchurBasis L D) (c : SchurBasis L r)
    (J : Matrix (Fin D) (Fin r) ℂ) (hJ : Jᴴ * J = 1) :
    ∃ K : Matrix (SchurIndex L D) (SchurIndex L r) ℂ, Kᴴ * K = 1 ∧ K * Kᴴ = q L b (J * Jᴴ) ∧
      ∀ (A : Op (Fin r)) (B : Op (Fin D)), B * J = J * A → q L b B * K = K * q L c A :=
  MixedCloning.Optimal.SWA.q_isometry_natural' L D r b c J hJ
