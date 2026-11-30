-- Prove2me | solution 1 for PhaseEncodedQGE.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T03:04:43.355667+00:00
-- url     : https://prove2.me/submissions/c83e6a26-0a10-413f-9984-3730df9a20b1

import Mathlib
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit

set_option autoImplicit false
open PhaseEncodedQGE Matrix

lemma prodBoole {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∏ i ∈ s, (if p i then (1 : ℂ) else 0)) = if ∀ i ∈ s, p i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i hi => by simp [h i hi])
  · push Not at h
    obtain ⟨i, hi, hp⟩ := h
    exact Finset.prod_eq_zero hi (by simp [hp])

lemma rot_deriv (P : Axis) (a b : Bool) :
    HasDerivAt (fun β : ℝ => rot P β a b) (-(Complex.I / 2) * pauli P a b) 0 := by
  have hc : HasDerivAt (fun β : ℝ => ((Real.cos (β / 2) : ℝ) : ℂ)) (((-Real.sin (0 / 2) * (1 / 2) : ℝ)) : ℂ) 0 := by
    exact HasDerivAt.ofReal_comp (((hasDerivAt_id' (0:ℝ)).div_const 2).cos)
  have hs : HasDerivAt (fun β : ℝ => ((Real.sin (β / 2) : ℝ) : ℂ)) (((Real.cos (0 / 2) * (1 / 2) : ℝ)) : ℂ) 0 := by
    exact HasDerivAt.ofReal_comp (((hasDerivAt_id' (0:ℝ)).div_const 2).sin)
  have h := (hc.mul_const ((1 : Matrix Bool Bool ℂ) a b)).sub ((hs.const_mul Complex.I).mul_const (pauli P a b))
  show HasDerivAt (fun β : ℝ => ((Real.cos (β / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * Real.sin (β / 2)) • pauli P) a b) _ 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine h.congr_deriv ?_
  simp only [zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, Complex.ofReal_zero,
    one_mul, Complex.ofReal_div, Complex.ofReal_one, zero_sub]
  push_cast
  ring

lemma rot_zero (P : Axis) : rot P 0 = 1 := by simp [rot]

lemma mixer_zero {n : ℕ} (P : Axis) : (mixer P 0 : Matrix (Outcome n) (Outcome n) ℂ) = 1 := by
  ext x y
  simp only [mixer, Matrix.of_apply, rot_zero, Matrix.one_apply]
  rw [prodBoole]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (funext fun v => h' v (Finset.mem_univ _))

lemma mixer_deriv {n : ℕ} (P : Axis) (x y : Outcome n) :
    HasDerivAt (fun β : ℝ => mixer P β x y) (-(Complex.I / 2) * generator P x y) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0:ℝ))
    (f := fun v β => rot P β (x v) (y v)) (fun v _ => rot_deriv P (x v) (y v))
  show HasDerivAt (fun β : ℝ => ∏ v : Fin n, rot P β (x v) (y v)) _ 0
  refine h.congr_deriv ?_
  simp only [rot_zero, Matrix.one_apply, prodBoole, smul_eq_mul, generator, Matrix.sum_apply, site,
    Matrix.of_apply, Finset.mul_sum, Finset.mem_erase]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have : (∀ i, i ≠ v ∧ i ∈ Finset.univ → x i = y i) ↔ (∀ j, j ≠ v → x j = y j) := by
    simp
  simp only [this]
  split_ifs <;> ring

lemma vec_ident {n : ℕ} (E K : Matrix (Outcome n) (Outcome n) ℂ) (prep : Outcome n → ℂ) (k : ℕ) :
    (K * E) *ᵥ (E ^ k *ᵥ prep) + E *ᵥ (∑ b ∈ Finset.Icc 1 k, (E ^ (k - b) * K * E ^ b) *ᵥ prep) =
      ∑ b ∈ Finset.Icc 1 (k + 1), (E ^ (k + 1 - b) * K * E ^ b) *ᵥ prep := by
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mulVec_sum,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hb' : b ≤ k := (Finset.mem_Icc.mp hb).2
  rw [Matrix.mulVec_mulVec, show k + 1 - b = (k - b) + 1 by omega, pow_succ', Matrix.mul_assoc E,
    Matrix.mul_assoc E]

lemma vec_deriv {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (G : SimpleGraph (Fin n)) (γ : ℝ) :
    ∀ k : ℕ, HasDerivAt (fun β : ℝ => ((mixer P β * edgeMat G γ) ^ k) *ᵥ prep)
      (∑ b ∈ Finset.Icc 1 k,
        ((edgeMat G γ ^ (k - b) * ((-(Complex.I / 2)) • generator P) * edgeMat G γ ^ b) *ᵥ prep)) 0 := by
  intro k
  induction k with
  | zero => simpa using hasDerivAt_const (0 : ℝ) prep
  | succ k ih =>
    have hfun : (fun β : ℝ => ((mixer P β * edgeMat G γ) ^ (k + 1)) *ᵥ prep) =
        fun β => (mixer P β * edgeMat G γ) *ᵥ (((mixer P β * edgeMat G γ) ^ k) *ᵥ prep) := by
      funext β; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hfun, ← vec_ident]
    apply hasDerivAt_pi.2
    intro x
    have hent : ∀ (β : ℝ) (y : Outcome n),
        (mixer P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) x y = mixer P β x y * edgePhase G γ y := by
      intro β y; simp [edgeMat, Matrix.mul_diagonal]
    show HasDerivAt (fun β : ℝ => ∑ y, (mixer P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) x y *
      (((mixer P β * edgeMat G γ) ^ k) *ᵥ prep) y) _ 0
    simp only [hent]
    have hD := fun y => ((mixer_deriv P x y).mul_const (edgePhase G γ y)).mul (hasDerivAt_pi.1 ih y)
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hD y)).congr_deriv ?_
    simp only [mixer_zero, Matrix.one_mul]
    generalize edgeMat G γ ^ k *ᵥ prep = W
    generalize (∑ b ∈ Finset.Icc 1 k,
        ((edgeMat G γ ^ (k - b) * ((-(Complex.I / 2)) • generator P) * edgeMat G γ ^ b) *ᵥ prep)) = D
    simp only [Pi.add_apply, mulVec, dotProduct, Matrix.mul_apply, edgeMat, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero,
      zero_mul, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G) (prep : Outcome n → ℂ)
    (P : Axis) (r : ℕ) (hr : 1 ≤ r) (γ : ℝ) (x : Outcome n) :
    bornDeriv prep P r G γ x =
      (starRingEnd ℂ (preMixer prep r G γ x) *
        ∑ b ∈ Finset.Icc 1 r,
          ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x).im := by
  have hV := hasDerivAt_pi.1 (vec_deriv prep P G γ r) x
  have hN := hV.norm_sq
  unfold bornDeriv born circuitState
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [hN.deriv, Complex.inner]
  have h0 : (((mixer P 0 * edgeMat G γ) ^ r) *ᵥ prep) x = preMixer prep r G γ x := by
    rw [mixer_zero, Matrix.one_mul, edgeMat, Matrix.diagonal_pow, Matrix.mulVec_diagonal]
    rfl
  rw [h0]
  have h1 : (∑ b ∈ Finset.Icc 1 r,
        ((edgeMat G γ ^ (r - b) * ((-(Complex.I / 2)) • generator P) * edgeMat G γ ^ b) *ᵥ prep)) x =
      -(Complex.I / 2) * ∑ b ∈ Finset.Icc 1 r,
          ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x := by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  generalize preMixer prep r G γ x = w
  generalize (∑ b ∈ Finset.Icc 1 r, ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x) = S
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring
