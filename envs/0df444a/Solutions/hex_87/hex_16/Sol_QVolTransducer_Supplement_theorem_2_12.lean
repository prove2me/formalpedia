-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_2_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:54:23.101948+00:00
-- url     : https://prove2.me/submissions/ad4b1a47-2787-4f71-879e-6628777f786a

import Mathlib
import Definitions.hex_4c.hex_c2.Def_QVolTransducer_transductionComplexity
import Definitions.hex_eb.hex_ad.Def_QVolTransducer_Supplement_IsBiAdvSolution
import Definitions.hex_a0.hex_d4.Def_QVolTransducer_Supplement_UniCanonical

open QVolTransducer.Supplement
open QVolTransducer QAlgorithms
open scoped Kronecker

private lemma inner_pubCat' {V K : Type*} [Fintype V] [Fintype K] (σ σ' : EuclideanSpace ℂ V)
    (w w' : EuclideanSpace ℂ K) :
    inner ℂ (pubCat σ w) (pubCat σ' w') = inner ℂ σ σ' + inner ℂ w w' := by
  simp only [pubCat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
    WithLp.ofLp_toLp, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]

private lemma act_mul' {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

private lemma inner_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a b : EuclideanSpace ℂ ι) :
    inner ℂ (act U a) (act U b) = inner ℂ a b := by
  simp only [act, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
  rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have h : U.conjTranspose * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  rw [h, Matrix.vecMul_one, dotProduct_comm]

private lemma act_fromBlocks' {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (M : Matrix K K ℂ) (σ : EuclideanSpace ℂ V) (w : EuclideanSpace ℂ K) :
    act (Matrix.fromBlocks 1 0 0 M) (pubCat σ w) = pubCat σ (act M w) := by
  simp only [act, pubCat, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec]
  congr 1
  ext i
  cases i <;> simp [Function.comp_def]

private lemma kron_one_mulVec' {H W : Type*} [Fintype H] [Fintype W] [DecidableEq W]
    (A : Matrix H H ℂ) (b : H × W → ℂ) (k : H) (j : W) :
    (Matrix.mulVec (A ⊗ₖ (1 : Matrix W W ℂ)) b) (k, j) = ∑ l, A k l * b (l, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_ite]

private lemma sum_curry' {H W : Type*} [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W]
    (A : Matrix H H ℂ) (a b : EuclideanSpace ℂ (H × W)) :
    ∑ h, ∑ h', A h h' * inner ℂ ((curryHW a) h) ((curryHW b) h') =
      inner ℂ a (act (A ⊗ₖ (1 : Matrix W W ℂ)) b) := by
  simp only [curryHW, act, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    PiLp.toLp_apply, dotProduct, Fintype.sum_prod_type, kron_one_mulVec', Pi.star_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem solution {V H W D : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    [Fintype W] [DecidableEq W] (T : UniCanonical V H W) (O : D → Matrix.unitaryGroup H ℂ)
    (σ τ : D → EuclideanSpace ℂ V) (w : D → EuclideanSpace ℂ (H × W))
    (hT : ∀ x, TransducesWith (T.apply (O x)) (σ x) (τ x) (w x)) :
    IsUniAdvSolution σ τ (fun x => (O x : Matrix H H ℂ)) (fun x => curryHW (w x)) := by
  intro x y
  have hx : act (T.apply (O x)) (pubCat (σ x) (w x)) = pubCat (τ x) (w x) := hT x
  have hy : act (T.apply (O y)) (pubCat (σ y) (w y)) = pubCat (τ y) (w y) := hT y
  set Mx : Matrix (H × W) (H × W) ℂ := (O x : Matrix H H ℂ) ⊗ₖ (1 : Matrix W W ℂ) with hMx
  set My : Matrix (H × W) (H × W) ℂ := (O y : Matrix H H ℂ) ⊗ₖ (1 : Matrix W W ℂ) with hMy
  have key : inner ℂ (τ x) (τ y) + inner ℂ (w x) (w y) =
      inner ℂ (σ x) (σ y) + inner ℂ (act Mx (w x)) (act My (w y)) := by
    rw [← inner_pubCat', ← hx, ← hy]
    simp only [UniCanonical.apply, act_mul']
    rw [inner_act_unitary _ T.U.2, act_fromBlocks', act_fromBlocks', inner_pubCat']
    rfl
  have h2 : inner ℂ (act Mx (w x)) (act My (w y)) =
      inner ℂ (w x) (act (((O x : Matrix H H ℂ).conjTranspose * (O y : Matrix H H ℂ)) ⊗ₖ
        (1 : Matrix W W ℂ)) (w y)) := by
    simp only [hMx, hMy, act, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hsub : act ((1 - (O x : Matrix H H ℂ).conjTranspose * (O y : Matrix H H ℂ)) ⊗ₖ
      (1 : Matrix W W ℂ)) (w y) = w y - act (((O x : Matrix H H ℂ).conjTranspose *
        (O y : Matrix H H ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) (w y) := by
    ext ⟨k, j⟩
    simp only [act, PiLp.sub_apply, WithLp.ofLp_toLp, kron_one_mulVec', Matrix.sub_apply,
      sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  show advForm (O x : Matrix H H ℂ) (O y) (curryHW (w x)) (curryHW (w y)) = _
  unfold advForm
  rw [sum_curry', hsub, inner_sub_right, ← h2]
  linear_combination key
