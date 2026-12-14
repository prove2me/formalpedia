-- Prove2me | solution 1 for ExactEmbezzlement.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:15:06.708631+00:00
-- url     : https://prove2.me/submissions/4f3c214c-a9f0-46ea-a166-fe24651cf71e

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_875406ee

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma O1 {d : ℕ} (f : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (i j : Fin d) :
    ∑ k, star (f i k) * f j k = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 f.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← h]
  simp [dotProduct, mul_comm]

lemma O2 {d : ℕ} (f : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (k l : Fin d) :
    ∑ i, f i k * star (f i l) = if k = l then 1 else 0 := by
  have h := f.sum_inner_mul_inner (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, PiLp.single_apply] at h
  have e : (starRingEnd ℂ) (if l = k then (1:ℂ) else 0) = if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  rw [e] at h
  exact h

lemma blockOp_apply' {d : ℕ} (R : BlockMat d H) (x : PiLp 2 (fun _ : Fin d => H)) (i : Fin d) :
    blockOp R x i = ∑ j, R i j (x j) := by
  simp [blockOp]

lemma iso_le {d : ℕ} (V : Fin d → Fin d → ℂ)
    (hV : ∀ k l, ∑ a, star (V a k) * V a l = if k = l then 1 else 0)
    (x : PiLp 2 (fun _ : Fin d => H)) :
    ‖blockOp (Matrix.of fun a k => V a k • (1 : H →L[ℂ] H)) x‖ ≤ ‖x‖ := by
  have hinner : ⟪blockOp (Matrix.of fun a k => V a k • (1 : H →L[ℂ] H)) x,
      blockOp (Matrix.of fun a k => V a k • (1 : H →L[ℂ] H)) x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [blockOp_apply', Matrix.of_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ a, V a l * ((starRingEnd ℂ) (V a k) * ⟪x k, x l⟫_ℂ) =
        (∑ a, star (V a k) * V a l) * ⟪x k, x l⟫_ℂ := by
      intro k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Complex.star_def]; ring
    simp only [e, hV, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ‖blockOp (Matrix.of fun a k => V a k • (1 : H →L[ℂ] H)) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
  nlinarith [norm_nonneg (blockOp (Matrix.of fun a k => V a k • (1 : H →L[ℂ] H)) x), norm_nonneg x]

lemma conj_eq {d : ℕ} (U : Fin d → Fin d → ℂ) (R Rt : BlockMat d H)
    (hRt : ∀ a b, Rt a b = ∑ k, ∑ l, (U a k * star (U b l)) • R k l) :
    blockOp Rt = (blockOp (Matrix.of fun a k => U a k • (1 : H →L[ℂ] H))).comp
      ((blockOp R).comp (blockOp (Matrix.of fun l b => star (U b l) • (1 : H →L[ℂ] H)))) := by
  ext x a
  simp only [ContinuousLinearMap.comp_apply, blockOp_apply', hRt, Matrix.of_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    map_sum, map_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [mul_comm]

lemma conj_contraction {d : ℕ} (U : Fin d → Fin d → ℂ)
    (hcol : ∀ k l, ∑ a, star (U a k) * U a l = if k = l then 1 else 0)
    (hrow : ∀ a b, ∑ k, U a k * star (U b k) = if a = b then 1 else 0)
    (R Rt : BlockMat d H) (hR : IsContraction R)
    (hRt : ∀ a b, Rt a b = ∑ k, ∑ l, (U a k * star (U b l)) • R k l) :
    IsContraction Rt := by
  unfold IsContraction at *
  rw [conj_eq U R Rt hRt]
  have h1 : ‖blockOp (Matrix.of fun a k => U a k • (1 : H →L[ℂ] H))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [one_mul]; exact iso_le U hcol x)
  have h2 : ‖blockOp (Matrix.of fun l b => star (U b l) • (1 : H →L[ℂ] H))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]
    apply iso_le (fun l b => star (U b l))
    intro k l
    simp only [star_star]
    exact hrow k l
  calc ‖(blockOp (Matrix.of fun a k => U a k • (1 : H →L[ℂ] H))).comp
        ((blockOp R).comp (blockOp (Matrix.of fun l b => star (U b l) • (1 : H →L[ℂ] H))))‖
      ≤ ‖blockOp (Matrix.of fun a k => U a k • (1 : H →L[ℂ] H))‖ *
        ‖(blockOp R).comp (blockOp (Matrix.of fun l b => star (U b l) • (1 : H →L[ℂ] H)))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖blockOp (Matrix.of fun a k => U a k • (1 : H →L[ℂ] H))‖ *
        (‖blockOp R‖ * ‖blockOp (Matrix.of fun l b => star (U b l) • (1 : H →L[ℂ] H))‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := by gcongr
    _ = 1 := by norm_num

lemma lhs_eq {d : ℕ} (φ : SchmidtState d) (R T : BlockMat d H) (ψ : H) (a c : Fin d) :
    ampLeft R (ampRight T (e0ψe0 φ ψ)) a c = R a φ.zero (T c φ.zero ψ) := by
  simp only [ampLeft, ampRight, e0ψe0, tensorCHC, map_smul, map_sum]
  simp [Pi.single_apply, ite_smul]

lemma K_eq {d : ℕ} (φ : SchmidtState d) (f g : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (R T : BlockMat d H) (ψ : H) (a c : Fin d) :
    (∑ k, ∑ l, (star (f a k) * f φ.zero l) • R k l)
        ((∑ m, ∑ n, (star (g c m) * g φ.zero n) • T m n) ψ) =
      ∑ k, star (f a k) • ∑ m, star (g c m) •
        ampLeft R (ampRight T (tensorCHC (fun a => f φ.zero a) ψ (fun c => g φ.zero c))) k m := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp only [ampLeft, ampRight, tensorCHC, map_sum, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun l _ =>
    Finset.sum_congr rfl (fun n _ => ?_)))
  congr 1; ring

lemma stepA {d : ℕ} (g : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (β : Fin d → ℂ) (v : H) (c : Fin d) :
    ∑ m, star (g c m) • ∑ i, (β i * g i m) • v = β c • v := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ i, ∑ m, star (g c m) * (β i * g i m) = β i * (if c = i then 1 else 0) := by
    intro i
    rw [← O1 g c i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  simp only [e, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma stepB {d : ℕ} (f : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (α : Fin d → ℝ) (v : H) (a c : Fin d) :
    ∑ k, star (f a k) • ((α c : ℂ) * f c k) • v = if a = c then (α a : ℂ) • v else 0 := by
  simp only [smul_smul, ← Finset.sum_smul]
  have e : ∑ k, star (f a k) * ((α c : ℂ) * f c k) = (α c : ℂ) * (if a = c then 1 else 0) := by
    rw [← O1 f a c, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [e]
  split_ifs with h
  · subst h; simp
  · simp

lemma Inv1 {d : ℕ} (f : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (z : Fin d → H) (k : Fin d) :
    ∑ a, f a k • ∑ k', star (f a k') • z k' = z k := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, O2 f k, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma swap_sum {d : ℕ} (s t : Fin d → ℂ) (W : Fin d → Fin d → H) :
    ∑ c, s c • ∑ k', t k' • W c k' = ∑ k', t k' • ∑ c, s c • W c k' := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  rw [mul_comm]

lemma Inv2 {d : ℕ} (f g : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (Z : Fin d → Fin d → H) (k m : Fin d) :
    ∑ a, f a k • ∑ c, g c m • ∑ k', star (f a k') • ∑ m', star (g c m') • Z k' m' = Z k m := by
  have e : ∀ a, ∑ c, g c m • ∑ k', star (f a k') • ∑ m', star (g c m') • Z k' m' =
      ∑ k', star (f a k') • Z k' m := by
    intro a
    rw [swap_sum]
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    rw [Inv1 g (fun m' => Z k' m') m]
  simp only [e]
  exact Inv1 f (fun k' => Z k' m) k

end P2M_875406ee

open P2M_875406ee in
theorem solution {d : ℕ} (φ : SchmidtState d)
    (f g : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H)
    (hR : ∀ i j, R i j ∈ M) (hT : ∀ i j, T i j ∈ M.commutant)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1) :
    let Uf : Matrix (Fin d) (Fin d) ℂ := fun a k => star (f a k)
    let Ug : Matrix (Fin d) (Fin d) ℂ := fun a k => star (g a k)
    let Rt : BlockMat d H := fun a b => ∑ k, ∑ l, (Uf a k * star (Uf b l)) • R k l
    let Tt : BlockMat d H := fun a b => ∑ k, ∑ l, (Ug a k * star (Ug b l)) • T k l
    let Rf : BlockMat d H := fun i j => ∑ k, ∑ l, (star (f i k) * f j l) • R k l
    let Tg : BlockMat d H := fun i j => ∑ k, ∑ l, (star (g i k) * g j l) • T k l
    (ampLeft R (ampRight T (tensorCHC (fun a => f φ.zero a) ψ (fun c => g φ.zero c))) =
        ExactEmbezzlement.flip (fun a b => ∑ i, (((φ.α i : ℝ) : ℂ) * f i a * g i b) • ψ) ↔
      IsBipartite M φ Rt Tt ψ) ∧
    (∀ i j, Rf i j = Rt i j) ∧ (∀ i j, Tg i j = Tt i j) ∧
    generated (Set.range fun i => Rf i φ.zero) = generated (Set.range fun i => Rt i φ.zero) ∧
    generated (Set.range fun i => Tg i φ.zero) = generated (Set.range fun i => Tt i φ.zero) := by
  intro Uf Ug Rt Tt Rf Tg
  have hRf : ∀ i j, Rf i j = Rt i j := by
    intro i j
    show ∑ k, ∑ l, (star (f i k) * f j l) • R k l =
      ∑ k, ∑ l, (star (f i k) * star (star (f j l))) • R k l
    simp only [star_star]
  have hTg : ∀ i j, Tg i j = Tt i j := by
    intro i j
    show ∑ k, ∑ l, (star (g i k) * g j l) • T k l =
      ∑ k, ∑ l, (star (g i k) * star (star (g j l))) • T k l
    simp only [star_star]
  have hRf' : (fun i => Rf i φ.zero) = (fun i => Rt i φ.zero) := funext fun i => hRf i φ.zero
  have hTg' : (fun i => Tg i φ.zero) = (fun i => Tt i φ.zero) := funext fun i => hTg i φ.zero
  refine ⟨?_, hRf, hTg, by rw [hRf'], by rw [hTg']⟩
  have hRt : ∀ a b, Rt a b = ∑ k, ∑ l, (star (f a k) * f b l) • R k l :=
    fun a b => (hRf a b).symm
  have hTt : ∀ a b, Tt a b = ∑ k, ∑ l, (star (g a k) * g b l) • T k l :=
    fun a b => (hTg a b).symm
  have K : ∀ a c, Rt a φ.zero (Tt c φ.zero ψ) = ∑ k, star (f a k) • ∑ m, star (g c m) •
      ampLeft R (ampRight T (tensorCHC (fun a => f φ.zero a) ψ (fun c => g φ.zero c))) k m := by
    intro a c
    rw [hRt, hTt]
    exact K_eq φ f g R T ψ a c
  constructor
  · intro h1
    unfold IsBipartite IsBipartiteIn
    refine ⟨?_, ?_, ?_, ?_, hψ, ?_⟩
    · intro i j
      show Rt i j ∈ M
      rw [hRt]
      exact sum_mem (fun k _ => sum_mem (fun l _ => M.toStarSubalgebra.smul_mem (hR k l) _))
    · intro i j
      show Tt i j ∈ M.commutant
      rw [hTt]
      exact sum_mem (fun k _ => sum_mem (fun l _ =>
        M.commutant.toStarSubalgebra.smul_mem (hT k l) _))
    · refine conj_contraction (fun a k => star (f a k)) ?_ ?_ R Rt hRc ?_
      · intro k l; simp only [star_star]; exact O2 f k l
      · intro a b; simp only [star_star]; exact O1 f a b
      · intro a b; rfl
    · refine conj_contraction (fun a k => star (g a k)) ?_ ?_ T Tt hTc ?_
      · intro k l; simp only [star_star]; exact O2 g k l
      · intro a b; simp only [star_star]; exact O1 g a b
      · intro a b; rfl
    · funext a c
      rw [lhs_eq]
      show Rt a φ.zero (Tt c φ.zero ψ) = if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0
      rw [K]
      have hX : ∀ k m, ampLeft R (ampRight T (tensorCHC (fun a => f φ.zero a) ψ
          (fun c => g φ.zero c))) k m = ∑ i, (((φ.α i : ℝ) : ℂ) * f i k * g i m) • ψ :=
        fun k m => congrFun (congrFun h1 k) m
      simp only [hX]
      have hA : ∀ k, ∑ m, star (g c m) • ∑ i, (((φ.α i : ℝ) : ℂ) * f i k * g i m) • ψ =
          (((φ.α c : ℝ) : ℂ) * f c k) • ψ :=
        fun k => stepA g (fun i => ((φ.α i : ℝ) : ℂ) * f i k) ψ c
      simp only [hA]
      exact stepB f φ.α ψ a c
  · intro h2
    obtain ⟨-, -, -, -, -, heq⟩ := h2
    have hE2 : ∀ a c, Rt a φ.zero (Tt c φ.zero ψ) =
        if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
      intro a c
      rw [← lhs_eq φ Rt Tt ψ a c, heq]
      rfl
    funext k m
    show _ = ∑ i, (((φ.α i : ℝ) : ℂ) * f i k * g i m) • ψ
    rw [← Inv2 f g (ampLeft R (ampRight T (tensorCHC (fun a => f φ.zero a) ψ
      (fun c => g φ.zero c)))) k m]
    simp only [← K, hE2]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul]
    congr 1
    ring
