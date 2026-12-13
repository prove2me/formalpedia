-- Prove2me | solution 1 for IlanSharonWolfson2026.lemma402
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:17:12.744881+00:00
-- url     : https://prove2.me/submissions/e6a76aac-002a-444d-9765-3fc901baa71b

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

section Aux
open Complex Matrix

lemma quad_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    |(star (WithLp.ofLp x) ⬝ᵥ A *ᵥ (WithLp.ofLp x)).re| ≤
      ∑ j, |hA.eigenvalues j| * ‖inner ℂ (hA.eigenvectorBasis j) x‖^2 := by
  have hx := (hA.eigenvectorBasis).sum_repr' x
  have h1 : A *ᵥ (WithLp.ofLp x) = ∑ j, (inner ℂ (hA.eigenvectorBasis j) x * (hA.eigenvalues j : ℂ)) • ⇑(hA.eigenvectorBasis j) := by
    conv_lhs => rw [← hx]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rfl
  have h2 : star (WithLp.ofLp x) ⬝ᵥ A *ᵥ (WithLp.ofLp x) = ∑ j, (hA.eigenvalues j : ℂ) * (‖inner ℂ (hA.eigenvectorBasis j) x‖^2 : ℝ) := by
    rw [h1]
    simp only [dotProduct_sum, dotProduct_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : star (WithLp.ofLp x) ⬝ᵥ ⇑(hA.eigenvectorBasis j) = inner ℂ x (hA.eigenvectorBasis j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      exact dotProduct_comm _ _
    have hc : inner ℂ x (hA.eigenvectorBasis j) = (starRingEnd ℂ) (inner ℂ (hA.eigenvectorBasis j) x) := (inner_conj_symm _ _).symm
    rw [smul_eq_mul, this, hc, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [h2, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Complex.re_ofReal_mul, Complex.ofReal_re, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖inner ℂ (hA.eigenvectorBasis j) x‖^2)]

lemma ptrace_le {Z X Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : Z ≃ Y × X) {A : Matrix Z Z ℂ} (hA : A.IsHermitian)
    {B : Matrix X X ℂ} (hB : B.IsHermitian)
    (hAB : ∀ x x', B x x' = ∑ y, A (e.symm (y, x)) (e.symm (y, x'))) :
    ∑ i, |hB.eigenvalues i| ≤ ∑ j, |hA.eigenvalues j| := by
  -- the embedded vectors
  let u : X → Y → EuclideanSpace ℂ Z := fun i y => WithLp.toLp 2 (fun z => if (e z).1 = y then (hB.eigenvectorBasis i) (e z).2 else 0)
  have hq : ∀ i, hB.eigenvalues i = ∑ y, (star (WithLp.ofLp (u i y)) ⬝ᵥ A *ᵥ (WithLp.ofLp (u i y))).re := by
    intro i
    rw [hB.eigenvalues_eq i, ← Complex.re_sum]
    congr 1
    simp only [dotProduct, mulVec, u, star_apply, Pi.star_apply]
    have conv : ∀ f : Z → ℂ, ∑ z, f z = ∑ y, ∑ x, f (e.symm (y, x)) := fun f => by
      rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
    refine congrArg Complex.re ?_
    simp only [conv, Equiv.apply_symm_apply]
    simp [mul_ite, ite_mul, hAB, Finset.mul_sum, apply_ite (starRingEnd ℂ), Finset.sum_ite_irrel]
    conv_lhs => simp only [Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hb : ∀ i, |hB.eigenvalues i| ≤ ∑ y, ∑ j, |hA.eigenvalues j| * ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖^2 := by
    intro i
    rw [hq i]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => quad_le hA _)
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  have hN : ∀ j y, ∑ i, ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖^2 = ∑ x, ‖(hA.eigenvectorBasis j) (e.symm (y, x))‖^2 := by
    intro j y
    let w' : EuclideanSpace ℂ X := WithLp.toLp 2 (fun x => (hA.eigenvectorBasis j) (e.symm (y, x)))
    have h3 : ∀ i, ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖ = ‖inner ℂ (hB.eigenvectorBasis i) w'‖ := by
      intro i
      rw [norm_inner_symm (hB.eigenvectorBasis i) w']
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, u, w', star_apply, Pi.star_apply]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp
    simp only [h3]
    rw [(hB.eigenvectorBasis).sum_sq_norm_inner_right w', EuclideanSpace.norm_sq_eq]
  have h1 : ∀ j, ∑ y, ∑ x, ‖(hA.eigenvectorBasis j) (e.symm (y, x))‖^2 = 1 := by
    intro j
    rw [← Fintype.sum_prod_type', Equiv.sum_comp e.symm (fun z => ‖(hA.eigenvectorBasis j) z‖^2)]
    have := (hA.eigenvectorBasis).orthonormal.1 j
    rw [← EuclideanSpace.norm_sq_eq, this]; norm_num

  refine le_of_eq ?_
  calc ∑ i, ∑ y, ∑ j, |hA.eigenvalues j| * ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖^2
      = ∑ y, ∑ i, ∑ j, |hA.eigenvalues j| * ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖^2 := Finset.sum_comm
    _ = ∑ y, ∑ j, ∑ i, |hA.eigenvalues j| * ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖^2 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ j, ∑ y, ∑ i, |hA.eigenvalues j| * ‖inner ℂ (hA.eigenvectorBasis j) (u i y)‖^2 := Finset.sum_comm
    _ = ∑ j, |hA.eigenvalues j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← Finset.mul_sum, hN]
        rw [h1, mul_one]

end Aux

namespace IlanSharonWolfson2026
open Complex Matrix

lemma pure_herm {X : Type*} (v : X → ℂ) : (pureState v).IsHermitian := by
  ext i j
  simp [pureState, Matrix.vecMulVec_apply, mul_comm]

lemma sigma_herm (K t g : ℕ) (φ : ℝ) : (sigma K t g φ).IsHermitian := by
  unfold sigma sigmaKey
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (pure_herm _).eq, Matrix.mul_assoc]
  simp

noncomputable def dd (K t g : ℕ) (a : Fin K) (x : Config t g) : ℂ :=
  ∏ c, ∏ i, if x c i then exp ((2 * Real.pi * a / K : ℝ) * I) else 1

lemma sigma_apply (K t g : ℕ) (φ : ℝ) (x x' : Config t g) :
    sigma K t g φ x x' = ∑ a : Fin K, ((1 / (K : ℝ) : ℝ) : ℂ) *
      (dd K t g a x * (copies t g φ x * star (copies t g φ x')) * star (dd K t g a x')) := by
  unfold sigma sigmaKey
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold keyOp
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal]
  simp [pureState, Matrix.vecMulVec_apply, dd]
  try ring
  try simp

noncomputable def cfgEquiv (t g : ℕ) : Config (t + 1) g ≃ (Fin g → Bool) × Config t g :=
  (Fin.snocEquiv (fun _ : Fin (t + 1) => Fin g → Bool)).symm

lemma cfgEquiv_symm (t g : ℕ) (y : Fin g → Bool) (x : Config t g) :
    (cfgEquiv t g).symm (y, x) = Fin.snoc (α := fun _ => Fin g → Bool) x y := by
  rfl

lemma copies_snoc (t g : ℕ) (φ : ℝ) (y : Fin g → Bool) (x : Config t g) :
    copies (t + 1) g φ ((cfgEquiv t g).symm (y, x)) = copies t g φ x * carrier g φ y := by
  rw [cfgEquiv_symm]
  unfold copies
  rw [Fin.prod_univ_castSucc]
  simp

lemma dd_snoc (K t g : ℕ) (a : Fin K) (y : Fin g → Bool) (x : Config t g) :
    dd K (t + 1) g a ((cfgEquiv t g).symm (y, x)) =
      dd K t g a x * ∏ i, if y i then exp ((2 * Real.pi * a / K : ℝ) * I) else 1 := by
  rw [cfgEquiv_symm]
  unfold dd
  rw [Fin.prod_univ_castSucc]
  simp

lemma norm_phase (α : ℝ) (g : ℕ) (y : Fin g → Bool) :
    ‖∏ i, if y i then exp ((α : ℝ) * I) else (1 : ℂ)‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I α
  · simp

lemma carrier_sum (g : ℕ) (hg : 1 ≤ g) (φ : ℝ) : ∑ y : Fin g → Bool, ‖carrier g φ y‖ ^ 2 = 1 := by
  have hne : (fun _ : Fin g => false) ≠ (fun _ : Fin g => true) := by
    intro h
    have := congrFun h ⟨0, hg⟩
    simp at this
  have hf : ∀ y : Fin g → Bool, ‖carrier g φ y‖ ^ 2 =
      (if y = (fun _ => false) then (1/2 : ℝ) else 0) + (if y = (fun _ => true) then (1/2 : ℝ) else 0) := by
    intro y
    unfold carrier
    by_cases h1 : y = fun _ => false
    · have h2 : ¬ y = fun _ => true := fun h => hne (h1.symm.trans h)
      simp [h1, hne]
    · by_cases h2 : y = fun _ => true
      · simp [h2, hne.symm, Complex.norm_exp_ofReal_mul_I]
      · simp [h1, h2]
  simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

lemma mul_star_norm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sigma_ptrace (K t g : ℕ) (hg : 1 ≤ g) (φ : ℝ) (x x' : Config t g) :
    ∑ y, sigma K (t + 1) g φ ((cfgEquiv t g).symm (y, x)) ((cfgEquiv t g).symm (y, x')) =
      sigma K t g φ x x' := by
  simp only [sigma_apply, copies_snoc, dd_snoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ y : Fin g → Bool,
      ((1 / (K : ℝ) : ℝ) : ℂ) *
        (dd K t g a x * (∏ i, if y i then exp ((2 * Real.pi * a / K : ℝ) * I) else 1)
          * (copies t g φ x * carrier g φ y * star (copies t g φ x' * carrier g φ y)) *
          star (dd K t g a x' * ∏ i, if y i then exp ((2 * Real.pi * a / K : ℝ) * I) else 1)) =
      ((1 / (K : ℝ) : ℝ) : ℂ) *
        (dd K t g a x * (copies t g φ x * star (copies t g φ x')) * star (dd K t g a x')) *
        ((‖carrier g φ y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have h1 := mul_star_norm (∏ i, if y i then exp ((2 * Real.pi * a / K : ℝ) * I) else (1 : ℂ))
    rw [norm_phase] at h1
    have h2 := mul_star_norm (carrier g φ y)
    rw [← h2]
    simp only [star_mul']
    simp only [one_pow, Complex.ofReal_one] at h1
    calc _ = ((1 / (K : ℝ) : ℝ) : ℂ) *
        (dd K t g a x * (copies t g φ x * star (copies t g φ x')) * star (dd K t g a x')) *
        ((∏ i, if y i then exp ((2 * Real.pi * a / K : ℝ) * I) else (1 : ℂ)) *
          star (∏ i, if y i then exp ((2 * Real.pi * a / K : ℝ) * I) else (1 : ℂ))) *
        (carrier g φ y * star (carrier g φ y)) := by ring
      _ = _ := by rw [h1]; ring
  simp only [key, ← Finset.mul_sum]
  rw [← Complex.ofReal_sum, carrier_sum g hg φ]
  simp

lemma lemma402_aux {K g : ℕ} (hg : 1 ≤ g) (φ θ : ℝ) (t : ℕ) :
    ∃ h₁ : (sigma K t g φ - sigma K t g θ).IsHermitian,
      ∃ h₂ : (sigma K (t + 1) g φ - sigma K (t + 1) g θ).IsHermitian,
        traceDist _ _ h₁ ≤ traceDist _ _ h₂ := by
  have h₁ := (sigma_herm K t g φ).sub (sigma_herm K t g θ)
  have h₂ := (sigma_herm K (t + 1) g φ).sub (sigma_herm K (t + 1) g θ)
  refine ⟨h₁, h₂, ?_⟩
  unfold traceDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine ptrace_le (cfgEquiv t g) h₂ h₁ ?_
  intro x x'
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, sigma_ptrace K t g hg]

end IlanSharonWolfson2026

theorem solution {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (φ θ : ℝ) (t : ℕ) :
    ∃ h₁ : (IlanSharonWolfson2026.sigma K t g φ - IlanSharonWolfson2026.sigma K t g θ).IsHermitian,
      ∃ h₂ : (IlanSharonWolfson2026.sigma K (t + 1) g φ - IlanSharonWolfson2026.sigma K (t + 1) g θ).IsHermitian,
        IlanSharonWolfson2026.traceDist _ _ h₁ ≤ IlanSharonWolfson2026.traceDist _ _ h₂ :=
  IlanSharonWolfson2026.lemma402_aux hg φ θ t
