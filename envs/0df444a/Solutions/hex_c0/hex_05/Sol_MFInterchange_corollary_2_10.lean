-- Prove2me | solution 1 for MFInterchange.corollary_2_10
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:54:51.505989+00:00
-- url     : https://prove2.me/submissions/46c99961-a1e6-4b6e-aebd-5c23e15b4128

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_1b.hex_73.Thm_MFInterchange_lemma_2_9
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl


end HeisenbergPort
end

section

/- The frequency-block expansion is adapted from the Apache-2.0 Formal Papers
DaviesSymmetry module for arXiv:2607.21798v1. -/

namespace DaviesPort.Covariance
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
private abbrev Mat (d : Type) := Matrix d d ℂ

private theorem gain_expansion {H : Mat d} (hH : H.IsHermitian) (A : J → Mat d)
    (ω : ℝ) (X : Mat d) :
    let D := ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = ω)
    let P := specProj hH
    jumpTwirl (fun j ↦ bohrComp hH (A j) ω) X =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) : bohrComp hH (A j) ω = ∑ p ∈ D, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Mat d ≃⋆ₐ[ℂ] Mat d) {H : Mat d} (hH : H.IsHermitian)
    (A : J → Mat d) (hP : ∀ e, φ (specProj hH e) = specProj hH e)
    (hT : ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y)) (ω : ℝ) (X : Mat d) :
    φ (jumpTwirl (fun j ↦ bohrComp hH (A j) ω) X) =
      jumpTwirl (fun j ↦ bohrComp hH (A j) ω) (φ X) := by
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

private theorem dissipators_eq (A : J → Mat d) (X : Mat d) :
    (∑ j, dissipator (A j)) X = jumpTwirl A X -
      (1 / 2 : ℂ) • (jumpTwirl A 1 * X + X * jumpTwirl A 1) := by
  simp only [LinearMap.sum_apply, dissipator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
    jumpTwirl, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_one, mul_assoc]

private theorem davies_covariant (φ : Mat d ≃⋆ₐ[ℂ] Mat d) {H : Mat d} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) (A : J → Mat d) (hP : ∀ e, φ (specProj hH e) = specProj hH e)
    (hT : ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y)) (X : Mat d) :
    φ (daviesGen hH γ A X) = daviesGen hH γ A (φ X) := by
  have freq (ω : ℝ) :
      φ ((∑ j, dissipator (bohrComp hH (A j) ω)) X) =
        (∑ j, dissipator (bohrComp hH (A j) ω)) (φ X) := by
    let B := fun j ↦ bohrComp hH (A j) ω
    have hg := gain_covariant φ hH A hP hT ω X
    have hl := gain_covariant φ hH A hP hT ω 1
    rw [map_one] at hl
    change φ ((∑ j, dissipator (B j)) X) = (∑ j, dissipator (B j)) (φ X)
    change φ (jumpTwirl B X) = jumpTwirl B (φ X) at hg
    change φ (jumpTwirl B 1) = jumpTwirl B 1 at hl
    rw [dissipators_eq, dissipators_eq, map_sub, map_smul, map_add, map_mul, map_mul, hg, hl]
  unfold daviesGen
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [LinearMap.smul_apply, map_smul, freq]

/-- Covariance under a single unitary symmetry, without choosing a group representation. -/
theorem unitary_davies_covariance (U : Matrix.unitaryGroup d ℂ) {H : Mat d} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) (A : J → Mat d) (hHR : Commute H U.val)
    (hT : ∀ Y, jumpTwirl A (U.val * Y * U.valᴴ) = U.val * jumpTwirl A Y * U.valᴴ) (X : Mat d) :
    daviesGen hH γ A (U.val * X * U.valᴴ) = U.val * daviesGen hH γ A X * U.valᴴ := by
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by
      rw [specProj_cfc]
      exact hHR.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  exact (davies_covariant φ hH γ A hP (fun Y ↦ (hT Y).symm) X).symm


end DaviesPort.Covariance
end

open MFInterchange Matrix Finset
namespace InterchangePort
variable {n d : ℕ}
private theorem tensorPow_mul (g h : Matrix (Fin d) (Fin d) ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

private theorem tensorPow_adjoint (g : Matrix (Fin d) (Fin d) ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

private theorem tensorPow_one : tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private theorem tensorPow_unitary (g : Matrix (Fin d) (Fin d) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

private theorem tensor_perm {d n : ℕ} (U : Matrix.specialUnitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin n)) : Q n U * P d σ = P d σ * Q n U := by
  classical
  ext x y
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, of_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h (z : Fin n → Fin d) : x = z ∘ σ.symm ↔ z = x ∘ σ := by
    constructor
    · intro e; subst x; ext i; simp
    · rintro rfl; ext i; simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold Q tensorPow
  simp only [of_apply, Function.comp_apply]
  exact (Equiv.prod_comp σ (fun i => (U : Matrix _ _ ℂ) (x i) (y (σ.symm i)))).symm.trans
    (by simp)


private theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]

private theorem perm_mul (π τ : Equiv.Perm (Fin n)) : P d π * P d τ = P d (π*τ) := by
  ext x y
  rw [perm_left]
  simp only [P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    change x j = y (τ.symm (π.symm j))
    simpa [Function.comp_apply] using congrFun h (π.symm j)
  · intro h
    funext j
    have hh := congrFun h (π j)
    change x (π j) = y (τ.symm (π.symm (π j))) at hh
    simpa using hh

private theorem ham_tensor (U : Matrix.specialUnitaryGroup (Fin d) ℂ) : Commute (Ham d n) (Q n U) := by
  unfold Ham
  apply Commute.smul_left
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  split_ifs
  · exact (tensor_perm U _).symm
  · exact Commute.zero_left _

private theorem swapSum_twice :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then swapOp d i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then swapOp d i j else 0) =
    ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then swapOp d i j else 0 := by
  classical
  have flip : (∑ i : Fin n, ∑ j : Fin n, if i < j then swapOp d i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if j < i then swapOp d i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [swapOp, Equiv.swap_comm j i]; rfl
  conv_lhs => rhs; rw [flip]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,not_lt_of_ge h.le]
  · simp
  · simp [h,h.ne',not_lt_of_ge h.le]

private theorem ham_perm (π : Equiv.Perm (Fin n)) : Commute (Ham d n) (P d π) := by
  classical
  unfold Ham
  apply Commute.smul_left
  let S := ∑ i : Fin n, ∑ j : Fin n, if i < j then swapOp d i j else 0
  change S * P d π = P d π * S
  have hh : (S+S)*P d π = P d π*(S+S) := by
    rw [show S+S = _ from swapSum_twice, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have reindex (f : Fin n → Fin n → Op d n) :
        (∑ i, ∑ j, f (π i) (π j)) = ∑ i, ∑ j, f i j := by
      simp_rw [Equiv.sum_comp π]
      exact Equiv.sum_comp π (fun i => ∑ j, f i j)
    rw [← reindex (fun i j => (if i ≠ j then swapOp d i j else 0) * P d π)]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h : i = j
    · subst j; simp
    · rw [if_pos (π.injective.ne h), if_pos h]
      unfold swapOp
      rw [perm_mul,perm_mul, Equiv.mul_swap_eq_swap_mul]
  rw [Matrix.add_mul, Matrix.mul_add] at hh
  ext x y
  have h := congrFun₂ hh x y
  simp only [Matrix.add_apply] at h
  linear_combination h / 2

private theorem completed_gain (G : GellMann d) (X : Op d n) :
    twirl G X = ((n : ℂ)*(d:ℂ)⁻¹^2) • X +
      DaviesMFHeis.jumpTwirl (fun p : Fin n × Fin (d^2-1) => MFInterchange.J G p.1 p.2) X := by
  classical
  have h_id (i : Fin n) : siteOp (d := d) i ((d:ℂ)⁻¹ • 1) = (d:ℂ)⁻¹ • 1 := by
    ext x y
    by_cases h : x = y
    · subst y; simp [siteOp, Matrix.one_apply]
    have hi : (∀ j ≠ i, x j = y j) → x i ≠ y i := fun e hx => h (funext fun j =>
      if hj : j = i then hj ▸ hx else e j hj)
    by_cases hs : ∀ j ≠ i, x j = y j
    · simp [siteOp, hs, Matrix.one_apply,hi hs,h]
    · simp [siteOp, hs, Matrix.one_apply,h]
  unfold twirl DaviesMFHeis.jumpTwirl
  simp only [Fintype.sum_prod_type, Fintype.sum_option, h_id, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [sq, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

end InterchangePort

open InterchangePort MFInterchange
theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (γ : ℝ → ℝ)
    (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)) (X : Op d n) :
    LlocW G γ n (conjQP U σ X) = conjQP U σ (LlocW G γ n X) := by
  let C : Matrix.unitaryGroup (Fin n → Fin d) ℂ :=
    ⟨Q n U * P d σ, (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (perm_unitary σ)⟩
  exact DaviesPort.Covariance.unitary_davies_covariance C (Ham_isHermitian d n) γ
    (fun p : Fin n × Fin (d^2-1) => MFInterchange.J G p.1 p.2)
    ((ham_tensor U).mul_right (ham_perm σ)) (fun Y => by
      have he := lemma_2_9 d n hd hn G U σ Y
      rw [completed_gain, completed_gain] at he
      change _ = C.val * _ * C.valᴴ at he
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at he
      exact add_left_cancel he) X
