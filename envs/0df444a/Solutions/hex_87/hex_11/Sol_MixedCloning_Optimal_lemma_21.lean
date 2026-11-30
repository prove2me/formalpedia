-- Prove2me | solution 1 for MixedCloning.Optimal.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:21:39.383119+00:00
-- url     : https://prove2.me/submissions/10df9162-62ac-4c1a-a5b6-3d9cb41d856c

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Theorems.hex_dc.hex_60.Thm_MixedCloning_Optimal_q_twirl
import Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank
import Theorems.hex_7c.hex_07.Thm_MixedCloning_Optimal_branch_family_props

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false

namespace MixedCloning.Optimal

namespace BR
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



theorem cont_kron {X a b c e : Type} [TopologicalSpace X] {f : X → Matrix a b ℂ}
    {g : X → Matrix c e ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => kronecker (f x) (g x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [kronecker, kroneckerMap_apply]
  exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp hf)).mul
    ((continuous_apply j.2).comp ((continuous_apply i.2).comp hg))

theorem kron_sum {a b c e ι : Type} [Fintype ι] (A : Matrix a b ℂ) (B : ι → Matrix c e ℂ) :
    ∑ i, kronecker A (B i) = kronecker A (∑ i, B i) := by
  ext x y
  simp [Matrix.sum_apply, kronecker, kroneckerMap_apply, Finset.mul_sum]

/-- `A ↦ A ⊗ 1` as a continuous linear map. -/
def kronOne (a b : Type) [Fintype a] [Fintype b] [DecidableEq b] :
    Matrix a a ℂ →L[ℂ] Matrix (a × b) (a × b) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => kronecker A (1 : Matrix b b ℂ)
      map_add' := fun A B => Matrix.add_kronecker A B 1
      map_smul' := fun c A => Matrix.smul_kronecker c A 1 }

theorem q_unit (L : YoungDiagram) {n : ℕ} (b : SchurBasis L n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    q L b (U : Op (Fin n)) * (q L b (U : Op (Fin n)))ᴴ = 1 := by
  rw [← q_adj, ← q_mul, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2, q_one]

theorem sum_alg {ι a b : Type} [Fintype ι] [Fintype a] [Fintype b] [DecidableEq b]
    (V W : Matrix (a × b) (a × b) ℂ) (X : Matrix a a ℂ) (P : ι → Matrix b b ℂ)
    (hP : ∑ i, P i = 1) : ∑ i, V * kronecker X (P i) * W = V * kronecker X 1 * W := by
  rw [← hP, ← kron_sum, Finset.mul_sum, Finset.sum_mul]

theorem kron_eq {a b c e : Type} (A : Matrix a b ℂ) (B : Matrix c e ℂ) :
    kronecker A B = kroneckerMap (fun x1 x2 => x1 * x2) A B := rfl

theorem term_alg {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    [DecidableEq c] [DecidableEq e]
    (V : Matrix (a × b) (a × b) ℂ) (X : Matrix a c ℂ) (Y : Matrix b e ℂ) :
    V * kronecker X Y * (1 : Matrix (c × e) (c × e) ℂ) * (kronecker X Y)ᴴ * Vᴴ =
      V * kronecker (X * Xᴴ) (Y * Yᴴ) * Vᴴ := by
  simp only [kron_eq]
  rw [Matrix.mul_one, Matrix.conjTranspose_kronecker, Matrix.mul_assoc V,
    Matrix.mul_kronecker_mul]

theorem fin_alg {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (A X : Matrix a a ℂ) (B : Matrix b b ℂ) (hB : B * Bᴴ = 1) :
    kronecker A B * kronecker X 1 * (kronecker A B)ᴴ = kronecker (A * X * Aᴴ) 1 := by
  simp only [kron_eq]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hB]

theorem l21 (d : ℕ) (L M : YoungDiagram)
    (hL : height L ≤ d+1) (hM : height M ≤ d+1)
    (E : BranchFamily d L) (G : BranchFamily d M)
    (hE : IsBranchFamily d L E) (hG : IsBranchFamily d M G)
    (L' : {L' : YoungDiagram // L' ∈ branches d L}) :
    (∑ M' : {M' : YoungDiagram // M' ∈ branches d M}, lift E G L' M' 1) =
      ((schurCount L'.val d : ℂ) / schurCount L (d+1)) • 1 := by
  have hGc := (branch_family_props d M hM G hG).2.2
  set bL := schurBasis L (d+1)
  set bM := schurBasis M (d+1)
  set EL : Matrix (SchurIndex L (d+1)) (SchurIndex L'.val d) ℂ := E L'
  have hcq : ∀ (N : YoungDiagram) (b : SchurBasis N (d+1)),
      Continuous fun U : Matrix.unitaryGroup (Fin (d+1)) ℂ => q N b (U : Op (Fin (d+1))) :=
    fun N b => (q_cont N b).comp continuous_subtype_val
  have hV := cont_kron (hcq L bL) (hcq M bM)
  have hc : ∀ M' : {M' : YoungDiagram // M' ∈ branches d M},
      Continuous (fun U : Matrix.unitaryGroup (Fin (d+1)) ℂ =>
        kronecker (q L bL (U : Op (Fin (d+1)))) (q M bM (U : Op (Fin (d+1)))) *
          kronecker EL (G M') * (1 : Op (SchurIndex L'.val d × SchurIndex M'.val d)) *
          (kronecker EL (G M'))ᴴ *
          (kronecker (q L bL (U : Op (Fin (d+1)))) (q M bM (U : Op (Fin (d+1)))))ᴴ) := fun M' =>
      ((((hV.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul hV.matrix_conjTranspose)
  have hh : Continuous (fun U : Matrix.unitaryGroup (Fin (d+1)) ℂ =>
      q L bL (U : Op (Fin (d+1))) * (EL * ELᴴ) * (q L bL (U : Op (Fin (d+1))))ᴴ) :=
    ((hcq L bL).matrix_mul continuous_const).matrix_mul (hcq L bL).matrix_conjTranspose
  calc (∑ M' : {M' : YoungDiagram // M' ∈ branches d M}, lift E G L' M' 1)
      = ∑ M' : {M' : YoungDiagram // M' ∈ branches d M}, ∫ U,
        kronecker (q L bL (U : Op (Fin (d+1)))) (q M bM (U : Op (Fin (d+1)))) *
          kronecker EL (G M') * (1 : Op (SchurIndex L'.val d × SchurIndex M'.val d)) *
          (kronecker EL (G M'))ᴴ *
          (kronecker (q L bL (U : Op (Fin (d+1)))) (q M bM (U : Op (Fin (d+1)))))ᴴ
            ∂haar (d+1) := rfl
    _ = ∫ U, ∑ M' : {M' : YoungDiagram // M' ∈ branches d M},
        kronecker (q L bL (U : Op (Fin (d+1)))) (q M bM (U : Op (Fin (d+1)))) *
          kronecker EL (G M') * (1 : Op (SchurIndex L'.val d × SchurIndex M'.val d)) *
          (kronecker EL (G M'))ᴴ *
          (kronecker (q L bL (U : Op (Fin (d+1)))) (q M bM (U : Op (Fin (d+1)))))ᴴ
            ∂haar (d+1) := (integral_finsetSum _ fun M' _ =>
              (hc M').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
    _ = ∫ U, kronOne (SchurIndex L (d+1)) (SchurIndex M (d+1))
          (q L bL (U : Op (Fin (d+1))) * (EL * ELᴴ) * (q L bL (U : Op (Fin (d+1))))ᴴ)
            ∂haar (d+1) := by
        congr 1
        funext U
        rw [Finset.sum_congr rfl (fun M' _ => term_alg _ EL (G M')),
          sum_alg _ _ _ (fun M' => G M' * (G M')ᴴ) hGc, fin_alg _ _ _ (q_unit M bM U)]
        rfl
    _ = kronOne (SchurIndex L (d+1)) (SchurIndex M (d+1))
          (∫ U, q L bL (U : Op (Fin (d+1))) * (EL * ELᴴ) * (q L bL (U : Op (Fin (d+1))))ᴴ
            ∂haar (d+1)) := ContinuousLinearMap.integral_comp_comm _
              (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = _ := by
        rw [q_twirl, Matrix.trace_mul_comm, (hE L').1, Matrix.trace_one, Fintype.card_fin,
          schurModule_finrank L'.val d]
        show kronecker _ 1 = _
        rw [kron_eq, Matrix.smul_kronecker, Matrix.one_kronecker_one]

end BR

end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (d : ℕ) (L M : YoungDiagram)
    (hL : height L ≤ d+1) (hM : height M ≤ d+1)
    (E : BranchFamily d L) (G : BranchFamily d M)
    (hE : IsBranchFamily d L E) (hG : IsBranchFamily d M G)
    (L' : {L' : YoungDiagram // L' ∈ branches d L}) :
    (∑ M' : {M' : YoungDiagram // M' ∈ branches d M}, lift E G L' M' 1) =
      ((schurCount L'.val d : ℂ) / schurCount L (d+1)) • 1 :=
  BR.l21 d L M hL hM E G hE hG L'
