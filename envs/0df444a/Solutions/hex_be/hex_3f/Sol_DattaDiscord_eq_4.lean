-- Prove2me | solution 1 for DattaDiscord.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:14:59.988234+00:00
-- url     : https://prove2.me/submissions/e68d5cdd-ba18-4504-af51-29000addb9c0

import Definitions.hex_58.hex_59.Def_DattaDiscord_dilated
import Definitions.hex_5a.hex_6e.Def_DattaDiscord_condState

open QAlgorithms (IsDensityMatrix vnEntropy traceLeft traceRight pureDensity)
open scoped ComplexConjugate Matrix ComplexOrder

namespace DattaDiscord

section aux
variable {B : Type*} [Fintype B] [DecidableEq B]

lemma ob_orth (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (j k : B) :
    ∑ b, conj (e j b) * e k b = if j = k then 1 else 0 := by
  have h2 := e.inner_eq_ite j k
  rw [PiLp.inner_apply] at h2
  simpa [mul_comm] using h2

lemma ob_compl (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (b b' : B) :
    ∑ j, e j b * conj (e j b') = if b = b' then 1 else 0 := by
  let U : Matrix B B ℂ := Matrix.of fun b j => e j b
  have h1 : Uᴴ * U = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [U] using ob_orth e j k
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 b) b'
  simpa [Matrix.mul_apply, Matrix.one_apply, U] using this
end aux

section main
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma dil_apply (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (a a' : A) (b b' c c' : B) :
    dilated e ρ ((a, b), c) ((a', b'), c') =
      (∑ b1, ∑ b2, conj (e c b1) * ρ (a, b1) (a', b2) * e c' b2) * (e c b * conj (e c' b')) := by
  simp only [dilated, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.of_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c']
    · simp [Matrix.single_apply]
    · intro k _ hk; simp [Matrix.single_apply, Ne.symm hk, hk]
    · simp
  · intro j _ hj; simp [Matrix.single_apply, Ne.symm hj, hj]
  · simp

lemma pd_apply (v : EuclideanSpace ℂ B) (b b' : B) : pureDensity v b b' = v b * conj (v b') := rfl

lemma kp_apply (M : Matrix B B ℂ) (a a' : A) (b b' : B) :
    Matrix.kronecker (1 : Matrix A A ℂ) M (a, b) (a', b') = (if a = a' then M b b' else 0) := by
  simp [Matrix.kronecker_apply, Matrix.one_apply]


lemma sandwich (M N : Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) (a a' : A) (b b' : B) :
    (Matrix.kronecker (1 : Matrix A A ℂ) M * ρ * Matrix.kronecker (1 : Matrix A A ℂ) N) (a, b) (a', b')
      = ∑ b1, ∑ b2, M b b1 * ρ (a, b1) (a', b2) * N b2 b' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kp_apply]
  simp [Finset.sum_mul, ite_mul, mul_ite, Finset.mul_sum]
  exact Finset.sum_comm

lemma left_mul (M : Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) (a a' : A) (b b' : B) :
    (Matrix.kronecker (1 : Matrix A A ℂ) M * ρ) (a, b) (a', b')
      = ∑ b1, M b b1 * ρ (a, b1) (a', b') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kp_apply]
  simp

/-- the block `⟨e_j|ρ|e_k⟩` -/
noncomputable def Xm (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (j k : B) : Matrix A A ℂ :=
  Matrix.of fun a a' => ∑ b1, ∑ b2, conj (e j b1) * ρ (a, b1) (a', b2) * e k b2

lemma Xm_psd (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.PosSemidef) (j : B) : (Xm e ρ j j).PosSemidef := by
  let V : Matrix (A × B) A ℂ := Matrix.of fun x a' => if x.1 = a' then e j x.2 else 0
  have : Xm e ρ j j = Vᴴ * ρ * V := by
    ext a a'
    simp only [Xm, V, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply]
    simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [apply_ite, ite_mul]
  rw [this]
  exact hρ.conjTranspose_mul_mul_same V

lemma tR_dil (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (a a' : A) (b b' : B) :
    traceRight (dilated e ρ) (a, b) (a', b') = ∑ c, Xm e ρ c c a a' * (e c b * conj (e c b')) := by
  simp [traceRight, dil_apply, Xm]

lemma tR_dil' (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) :
    traceRight (dilated e ρ) = ∑ j, Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ *
      Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [tR_dil, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sandwich]
  simp only [Xm, Matrix.of_apply, pd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  ring

lemma trK (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) (j : B) :
    traceRight (Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ) = Xm e ρ j j := by
  ext a a'
  simp only [traceRight, Matrix.of_apply, left_mul, Xm, pd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  ring

lemma trace_Xm (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) (j : B) :
    Matrix.trace (Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ) = Matrix.trace (Xm e ρ j j) := by
  rw [← trK]
  simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

lemma prob_cast (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.PosSemidef) (j : B) :
    ((outcomeProb ρ (pureDensity (e j)) : ℝ) : ℂ) = Matrix.trace (Xm e ρ j j) := by
  have h := (Xm_psd e ρ hρ j).trace_nonneg
  rw [outcomeProb, trace_Xm]
  rw [Complex.nonneg_iff] at h
  apply Complex.ext <;> simp [← h.2]

lemma prob_smul_cond (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.PosSemidef) (j : B) :
    ((outcomeProb ρ (pureDensity (e j)) : ℝ) : ℂ) • condState ρ (pureDensity (e j)) = Xm e ρ j j := by
  unfold condState
  rw [trK, smul_smul]
  by_cases h : ((outcomeProb ρ (pureDensity (e j)) : ℝ) : ℂ) = 0
  · have h0 : Matrix.trace (Xm e ρ j j) = 0 := by rw [← prob_cast e ρ hρ]; exact h
    rw [(Xm_psd e ρ hρ j).trace_eq_zero_iff] at h0
    simp [h0]
  · rw [mul_inv_cancel₀ h, one_smul]

lemma kr_apply {α β γ δ : Type*} (X : Matrix α β ℂ) (Y : Matrix γ δ ℂ) (a : α) (b : β) (c : γ) (d : δ) :
    Matrix.kronecker X Y (a, c) (b, d) = X a b * Y c d := rfl

lemma tR_dil_cond (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.PosSemidef) :
    traceRight (dilated e ρ) = ∑ j, (outcomeProb ρ (pureDensity (e j)) : ℂ) •
      Matrix.kronecker (condState ρ (pureDensity (e j))) (pureDensity (e j)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [tR_dil, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun (prob_smul_cond e ρ hρ j) a) a'
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  simp only [Matrix.smul_apply, kr_apply, smul_eq_mul, pd_apply, ← mul_assoc, this]

lemma tL_dil (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (b b' c c' : B) :
    traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ)) (b, c) (b', c')
      = (∑ a, Xm e ρ c c' a a) * (e c b * conj (e c' b')) := by
  simp only [traceLeft, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, dil_apply, Xm, Finset.sum_mul]

lemma sum3_comm (f : A → B → B → ℂ) :
    ∑ a, ∑ b1, ∑ b2, f a b1 b2 = ∑ b2, ∑ b1, ∑ a, f a b1 b2 := by
  calc ∑ a, ∑ b1, ∑ b2, f a b1 b2 = ∑ b1, ∑ a, ∑ b2, f a b1 b2 := Finset.sum_comm
    _ = ∑ b1, ∑ b2, ∑ a, f a b1 b2 := Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma tL_dil' (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) :
    traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ)) =
      ∑ j, ∑ k, Matrix.kronecker (pureDensity (e j) * traceLeft ρ * pureDensity (e k))
        (Matrix.single j k (1 : ℂ)) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  rw [tL_dil]
  simp only [Matrix.sum_apply, kr_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c']
    · simp only [and_self, if_true, mul_one, Matrix.mul_apply, pd_apply, traceLeft, Matrix.of_apply,
        Xm, Finset.sum_mul, Finset.mul_sum]
      refine (sum3_comm _).trans ?_
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ =>
        Finset.sum_congr rfl fun a _ => ?_
      ring
    · intro k _ hk; simp [Ne.symm hk, hk]
    · simp
  · intro j _ hj; simp [Ne.symm hj, hj]
  · simp

lemma tRL_dil (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.PosSemidef) :
    traceRight (traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ))) =
      ∑ j, (outcomeProb ρ (pureDensity (e j)) : ℂ) • pureDensity (e j) := by
  ext b b'
  simp only [traceRight, Matrix.of_apply, tL_dil, Matrix.sum_apply, Matrix.smul_apply, pd_apply,
    prob_cast e ρ hρ, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.trace]

lemma dil_eq (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) :
    dilated e ρ = (Matrix.of fun (x : (A × B) × B) (p : A × B) =>
      if x.1.1 = p.1 then e x.2 x.1.2 * conj (e x.2 p.2) else 0) * ρ *
      (Matrix.of fun (x : (A × B) × B) (p : A × B) =>
      if x.1.1 = p.1 then e x.2 x.1.2 * conj (e x.2 p.2) else 0)ᴴ := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [dil_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.conjTranspose_apply]
  simp [Finset.sum_mul, Finset.mul_sum, apply_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma pd_idem (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (j : B) :
    pureDensity (e j) * pureDensity (e j) = pureDensity (e j) := by
  ext b b'
  simp only [Matrix.mul_apply, pd_apply]
  have h := ob_orth e j j
  simp only [if_true] at h
  calc ∑ x, e j b * conj (e j x) * (e j x * conj (e j b'))
      = e j b * conj (e j b') * ∑ x, conj (e j x) * e j x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h]; ring

lemma pd_sum (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) :
    ∑ j, pureDensity (e j) = 1 := by
  ext b b'
  simp only [Matrix.sum_apply, pd_apply, Matrix.one_apply]
  exact ob_compl e b b'

lemma trace_dil (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.trace = 1) : (dilated e ρ).trace = 1 := by
  have h1 : (dilated e ρ).trace = (traceRight (dilated e ρ)).trace := by
    simp [Matrix.trace, traceRight, Fintype.sum_prod_type]
  rw [h1, tR_dil', Matrix.trace_sum]
  have h2 : ∀ j, (Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ *
      Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j))).trace
      = (Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ).trace := by
    intro j
    rw [Matrix.trace_mul_cycle]
    have : Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) *
        Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) =
        Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) := by
      have h := Matrix.mul_kronecker_mul (1 : Matrix A A ℂ) (1 : Matrix A A ℂ) (pureDensity (e j)) (pureDensity (e j))
      rw [Matrix.one_mul, pd_idem] at h
      exact h.symm
    rw [this]
  simp only [h2]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  have : ∑ j, Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, kr_apply, ← Finset.mul_sum, pd_apply]
    rw [ob_compl e b b']
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [Matrix.one_apply, h1, h2]
  rw [this, Matrix.one_mul, hρ]

end main
end DattaDiscord


open DattaDiscord

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ)
    (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) :
    IsDensityMatrix (dilated e ρ) ∧
    traceRight (dilated e ρ) = ∑ j, Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ *
      Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) ∧
    traceRight (dilated e ρ) = ∑ j, (outcomeProb ρ (pureDensity (e j)) : ℂ) •
      Matrix.kronecker (condState ρ (pureDensity (e j))) (pureDensity (e j)) ∧
    traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ)) =
      ∑ j, ∑ k, Matrix.kronecker (pureDensity (e j) * traceLeft ρ * pureDensity (e k))
        (Matrix.single j k (1 : ℂ)) ∧
    traceRight (traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ))) =
      ∑ j, (outcomeProb ρ (pureDensity (e j)) : ℂ) • pureDensity (e j) := by
  refine ⟨⟨?_, trace_dil e ρ hρ.2⟩, tR_dil' e ρ, tR_dil_cond e ρ hρ.1, tL_dil' e ρ, tRL_dil e ρ hρ.1⟩
  rw [dil_eq]
  exact hρ.1.mul_mul_conjTranspose_same _
