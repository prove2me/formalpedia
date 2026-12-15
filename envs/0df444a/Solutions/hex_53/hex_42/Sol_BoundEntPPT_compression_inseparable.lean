-- Prove2me | solution 1 for BoundEntPPT.compression_inseparable
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:03:41.131991+00:00
-- url     : https://prove2.me/submissions/8db72f17-bc87-4fe2-942d-c96ee8ec7492

import Mathlib
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
open scoped Matrix ComplexOrder

namespace BoundEntPPT
open QAlgorithms.Entanglement

lemma sep_zero {I J : Type*} [Fintype I] [Fintype J] :
    IsSeparablePositive (0 : Matrix (I × J) (I × J) ℂ) := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j
  · simp

lemma sep_add {I J : Type*} [Fintype I] [Fintype J] {X Y : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) (hY : IsSeparablePositive Y) : IsSeparablePositive (X + Y) := by
  obtain ⟨q1, w1, A1, B1, hw1, hd1, rfl⟩ := hX
  obtain ⟨q2, w2, A2, B2, hw2, hd2, rfl⟩ := hY
  refine ⟨q1 + q2, Fin.append w1 w2, Fin.append A1 A2, Fin.append B1 B2, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hw1, hw2]
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hd1, hd2]
  · rw [Fin.sum_univ_add]; simp

lemma sep_sum {I J : Type*} [Fintype I] [Fintype J] :
    ∀ {m : ℕ} (f : Fin m → Matrix (I × J) (I × J) ℂ), (∀ i, IsSeparablePositive (f i)) →
      IsSeparablePositive (∑ i, f i) := by
  intro m
  induction m with
  | zero => intro f _; simpa using sep_zero
  | succ n ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc]
    exact sep_add (ih _ fun i => hf _) (hf _)

lemma psd_smul_density (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ d : Matrix (Fin 2) (Fin 2) ℂ, QAlgorithms.IsDensityMatrix d ∧
      M = (t : ℂ) • d := by
  have hnn : 0 ≤ M.trace := hM.trace_nonneg
  have him : M.trace.im = 0 := ((Complex.nonneg_iff.1 hnn).2).symm
  have hre : 0 ≤ M.trace.re := (Complex.nonneg_iff.1 hnn).1
  have hMt : M.trace = (M.trace.re : ℂ) := Complex.ext (by simp) (by simp [him])
  by_cases h0 : M.trace.re = 0
  · have : M.trace = 0 := by rw [hMt, h0]; simp
    have hM0 : M = 0 := (hM.trace_eq_zero_iff).1 this
    refine ⟨0, le_refl _, Matrix.vecMulVec (Pi.single 0 1) (star (Pi.single (0 : Fin 2) (1:ℂ))), ⟨?_, ?_⟩, ?_⟩
    · exact Matrix.posSemidef_vecMulVec_self_star _
    · simp [Matrix.trace, Matrix.vecMulVec_apply, Fin.sum_univ_two, Pi.single_apply]
    · simp [hM0]
  · have hpos : 0 < M.trace.re := lt_of_le_of_ne hre (Ne.symm h0)
    have hinv : (0:ℝ) ≤ (M.trace.re)⁻¹ := inv_nonneg.2 hre
    refine ⟨M.trace.re, hre, (((M.trace.re)⁻¹ : ℝ) : ℂ) • M, ⟨?_, ?_⟩, ?_⟩
    · exact hM.smul (Complex.zero_le_real.2 hinv)
    · rw [Matrix.trace_smul, hMt, smul_eq_mul, ← Complex.ofReal_mul]
      simp [h0]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0]; simp

lemma sep_term (w : ℝ) (hw : 0 ≤ w) (M1 M2 : Matrix (Fin 2) (Fin 2) ℂ) (h1 : M1.PosSemidef)
    (h2 : M2.PosSemidef) :
    IsSeparablePositive ((w : ℂ) • Matrix.kronecker M1 M2) := by
  obtain ⟨t1, ht1, d1, hd1, rfl⟩ := psd_smul_density M1 h1
  obtain ⟨t2, ht2, d2, hd2, rfl⟩ := psd_smul_density M2 h2
  refine ⟨1, fun _ => w * t1 * t2, fun _ => d1, fun _ => d2, fun _ => by positivity,
    fun _ => ⟨hd1, hd2⟩, ?_⟩
  ext p r
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  push_cast; ring

lemma sep_local {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ) (X : Matrix (I × J) (I × J) ℂ)
    (h : IsSeparablePositive X) :
    IsSeparablePositive (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  obtain ⟨q, w, A', B', hw, hd, rfl⟩ := h
  have : Matrix.kronecker A B * (∑ j, (w j : ℂ) • Matrix.kronecker (A' j) (B' j)) *
      (Matrix.kronecker A B)ᴴ = ∑ j, (w j : ℂ) •
        Matrix.kronecker (A * A' j * Aᴴ) (B * B' j * Bᴴ) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.kronecker, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [this]
  exact sep_sum _ fun j => sep_term _ (hw j) _ _
    ((hd j).1.1.mul_mul_conjTranspose_same A) ((hd j).2.1.mul_mul_conjTranspose_same B)

lemma product_vec_sep (y : Fin 2 × Fin 2 → ℂ) (u w : Fin 2 → ℂ) (h : ∀ a b, y (a, b) = u a * w b) :
    IsSeparablePositive (Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => y p) (star fun p : Fin 2 × Fin 2 => y p)) := by
  have : Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => y p) (star fun p : Fin 2 × Fin 2 => y p) =
      ((1:ℝ) : ℂ) • Matrix.kronecker (Matrix.vecMulVec u (star u)) (Matrix.vecMulVec w (star w)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.vecMulVec_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, h]
    ring
  rw [this]
  exact sep_term _ zero_le_one _ _ (Matrix.posSemidef_vecMulVec_self_star _)
    (Matrix.posSemidef_vecMulVec_self_star _)

lemma bad_factor {I : Type*} [Fintype I] (A : Matrix (Fin 2) I ℂ) (c : Fin 2 → ℂ) (hc : c ≠ 0)
    (h : Aᴴ *ᵥ c = 0) : ∃ u : Fin 2 → ℂ, ∃ v : I → ℂ, ∀ a i, A a i = u a * v i := by
  set d : Fin 2 → ℂ := fun a => starRingEnd ℂ (c a) with hd
  have hd0 : d ≠ 0 := by
    intro h0; apply hc; ext a
    have := congrFun h0 a
    simpa [hd] using this
  have h' : ∀ i, d 0 * A 0 i + d 1 * A 1 i = 0 := by
    intro i
    have := congrFun h i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply] at this
    have := congrArg (starRingEnd ℂ) this
    simp at this
    simp only [hd]
    linear_combination this
  by_cases h1 : d 1 = 0
  · have h0 : d 0 ≠ 0 := by
      intro h0; apply hd0; ext a; fin_cases a <;> simp [h0, h1]
    refine ⟨![0, 1], A 1, fun a i => ?_⟩
    have := h' i
    rw [h1] at this
    have h2 : d 0 * A 0 i = 0 := by simpa using this
    have hA0 : A 0 i = 0 := (mul_eq_zero.1 h2).resolve_left h0
    fin_cases a <;> simp [hA0]
  · refine ⟨![1, -(d 0 / d 1)], A 0, fun a i => ?_⟩
    have := h' i
    have hA1 : A 1 i = -(d 0 / d 1) * A 0 i := by
      field_simp; linear_combination this
    fin_cases a <;> simp [hA1]

lemma bad_left_sep {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef) (A : Matrix (Fin 2) I ℂ)
    (B : Matrix (Fin 2) J ℂ) (c : Fin 2 → ℂ) (hc : c ≠ 0) (h : Aᴴ *ᵥ c = 0) :
    IsSeparablePositive (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  obtain ⟨u, v, huv⟩ := bad_factor A c hc h
  obtain ⟨m, x, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hX
  have : Matrix.kronecker A B * (∑ k, Matrix.vecMulVec (x k) (star (x k))) *
      (Matrix.kronecker A B)ᴴ = ∑ k, Matrix.vecMulVec (Matrix.kronecker A B *ᵥ x k)
        (star (Matrix.kronecker A B *ᵥ x k)) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [this]
  refine sep_sum _ fun k => product_vec_sep _ u (fun b => ∑ i, ∑ j, v i * B b j * x k (i, j)) ?_
  intro a b
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, huv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bad_right_sep {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef) (A : Matrix (Fin 2) I ℂ)
    (B : Matrix (Fin 2) J ℂ) (c : Fin 2 → ℂ) (hc : c ≠ 0) (h : Bᴴ *ᵥ c = 0) :
    IsSeparablePositive (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  obtain ⟨u, v, huv⟩ := bad_factor B c hc h
  obtain ⟨m, x, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hX
  have : Matrix.kronecker A B * (∑ k, Matrix.vecMulVec (x k) (star (x k))) *
      (Matrix.kronecker A B)ᴴ = ∑ k, Matrix.vecMulVec (Matrix.kronecker A B *ᵥ x k)
        (star (Matrix.kronecker A B *ᵥ x k)) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [this]
  refine sep_sum _ fun k => product_vec_sep _ (fun a => ∑ i : I, ∑ j : J, A a i * v j * x k (i, j)) u ?_
  intro a b
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, huv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma exists_proj {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix (Fin 2) I ℂ)
    (hA : ∀ c : Fin 2 → ℂ, Aᴴ *ᵥ c = 0 → c = 0) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = 2 ∧ A * P = A := by
  set G : Matrix (Fin 2) (Fin 2) ℂ := A * Aᴴ with hG
  have hGh : G.IsHermitian := by
    simp [hG, Matrix.IsHermitian, Matrix.conjTranspose_mul]
  have hinj : Function.Injective G.mulVec := by
    have key : ∀ c : Fin 2 → ℂ, G *ᵥ c = 0 → c = 0 := by
      intro c hc'
      apply hA
      have h1 : star c ⬝ᵥ (G *ᵥ c) = 0 := by rw [hc']; simp
      have h2 : star c ⬝ᵥ (G *ᵥ c) = star (Aᴴ *ᵥ c) ⬝ᵥ (Aᴴ *ᵥ c) := by
        rw [hG, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        simp
      rw [h2] at h1
      exact dotProduct_star_self_eq_zero.1 (by simpa [dotProduct_comm] using h1)
    intro c1 c2 h12
    have : G *ᵥ (c1 - c2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    exact sub_eq_zero.1 (key _ this)
  have hU : IsUnit G := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hUd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hU
  have hGi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hUd
  have hiG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hUd
  have hGinvh : (G⁻¹).IsHermitian := hGh.inv
  refine ⟨Aᴴ * G⁻¹ * A, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hGinvh.eq, Matrix.mul_assoc]
  · calc Aᴴ * G⁻¹ * A * (Aᴴ * G⁻¹ * A) = Aᴴ * G⁻¹ * (A * Aᴴ) * G⁻¹ * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᴴ * G⁻¹ * A := by rw [← hG, Matrix.mul_assoc Aᴴ G⁻¹ G, hiG]; simp [Matrix.mul_assoc]
  · have hA2 : A * (Aᴴ * G⁻¹ * A) = A := by
      calc A * (Aᴴ * G⁻¹ * A) = (A * Aᴴ) * G⁻¹ * A := by simp only [Matrix.mul_assoc]
        _ = A := by rw [← hG, hGi]; simp
    have hle : (Aᴴ * G⁻¹ * A).rank ≤ 2 := by
      calc (Aᴴ * G⁻¹ * A).rank = (Aᴴ * (G⁻¹ * A)).rank := by rw [Matrix.mul_assoc]
        _ ≤ (G⁻¹ * A).rank := Matrix.rank_mul_le_right _ _
        _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height _
        _ = 2 := by simp
    have hG2 : G.rank = 2 := by
      rw [Matrix.rank_of_isUnit G hU]; simp
    have hge : 2 ≤ (Aᴴ * G⁻¹ * A).rank := by
      calc 2 = G.rank := hG2.symm
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
        _ = (A * (Aᴴ * G⁻¹ * A)).rank := by rw [hA2]
        _ ≤ (Aᴴ * G⁻¹ * A).rank := Matrix.rank_mul_le_right _ _
    omega
  · calc A * (Aᴴ * G⁻¹ * A) = (A * Aᴴ) * G⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [← hG, hGi]; simp


theorem compression_inseparable' {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef)
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ)
    (h : ¬ QAlgorithms.Entanglement.IsSeparablePositive
      (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ)) :
    ∃ PA : Matrix I I ℂ, ∃ PB : Matrix J J ℂ,
      (PA.IsHermitian ∧ PA * PA = PA ∧ PA.rank = 2) ∧
      (PB.IsHermitian ∧ PB * PB = PB ∧ PB.rank = 2) ∧
      A * PA = A ∧ B * PB = B ∧
      Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ =
        Matrix.kronecker A B * (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *
          (Matrix.kronecker A B)ᴴ ∧
      ¬ QAlgorithms.Entanglement.IsSeparablePositive
        (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) := by
  have hA : ∀ c : Fin 2 → ℂ, Aᴴ *ᵥ c = 0 → c = 0 := by
    intro c hc
    by_contra hne
    exact h (bad_left_sep X hX A B c hne hc)
  have hB : ∀ c : Fin 2 → ℂ, Bᴴ *ᵥ c = 0 → c = 0 := by
    intro c hc
    by_contra hne
    exact h (bad_right_sep X hX A B c hne hc)
  obtain ⟨PA, hPAh, hPAi, hPAr, hAPA⟩ := exists_proj A hA
  obtain ⟨PB, hPBh, hPBi, hPBr, hBPB⟩ := exists_proj B hB
  have hKQ : Matrix.kronecker A B * Matrix.kronecker PA PB = Matrix.kronecker A B := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hAPA, hBPB]
  have hQh : (Matrix.kronecker PA PB)ᴴ = Matrix.kronecker PA PB := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, hPAh.eq, hPBh.eq]
  have heq : Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ =
      Matrix.kronecker A B * (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *
        (Matrix.kronecker A B)ᴴ := by
    have h2 : (Matrix.kronecker A B)ᴴ = Matrix.kronecker PA PB * (Matrix.kronecker A B)ᴴ := by
      conv_lhs => rw [← hKQ]
      rw [Matrix.conjTranspose_mul, hQh]
    calc Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ
        = (Matrix.kronecker A B * Matrix.kronecker PA PB) * X *
            (Matrix.kronecker PA PB * (Matrix.kronecker A B)ᴴ) := by rw [hKQ, ← h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨PA, PB, ⟨hPAh, hPAi, hPAr⟩, ⟨hPBh, hPBi, hPBr⟩, hAPA, hBPB, heq, fun hs => h ?_⟩
  rw [heq]
  exact sep_local A B _ hs

end BoundEntPPT

open BoundEntPPT in
theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef)
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ)
    (h : ¬ QAlgorithms.Entanglement.IsSeparablePositive
      (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ)) :
    ∃ PA : Matrix I I ℂ, ∃ PB : Matrix J J ℂ,
      (PA.IsHermitian ∧ PA * PA = PA ∧ PA.rank = 2) ∧
      (PB.IsHermitian ∧ PB * PB = PB ∧ PB.rank = 2) ∧
      A * PA = A ∧ B * PB = B ∧
      Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ =
        Matrix.kronecker A B * (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *
          (Matrix.kronecker A B)ᴴ ∧
      ¬ QAlgorithms.Entanglement.IsSeparablePositive
        (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) :=
  BoundEntPPT.compression_inseparable' X hX A B h
