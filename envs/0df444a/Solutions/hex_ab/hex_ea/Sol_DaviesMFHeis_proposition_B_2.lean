-- Prove2me | solution 1 for DaviesMFHeis.proposition_B_2
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:08:32.097807+00:00
-- url     : https://prove2.me/submissions/97ee767f-1286-45c1-b742-d49fba9c44fa

/- The gain expansion is adapted from the Apache-2.0 Formal Papers proof of arXiv:2607.21798v1. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

namespace HeisenbergPort
open Matrix
variable {d : Type} [Fintype d] [DecidableEq d]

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

/-- **Proposition B.2** (p. 30). If `[H, R_g] = 0` and `T_J(R_g X R_g^{−1}) = R_g T_J(X) R_g^{−1}` for
all `g, X`, then the Davies generator `L_J` is an intertwiner: `L_J(R_g X R_g^{−1}) = R_g L_J(X)
R_g^{−1}` for all `g, X`. -/
theorem proposition_B_2 {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (R : G →* Matrix.unitaryGroup ι ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (γ : ℝ → ℝ)
    {J : Type} [Fintype J] (A : J → Matrix ι ι ℂ)
    (hHR : ∀ g, H * (R g : Matrix ι ι ℂ) = (R g : Matrix ι ι ℂ) * H)
    (hT : ∀ g, ∀ X : Matrix ι ι ℂ,
      jumpTwirl A ((R g : Matrix ι ι ℂ) * X * (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) =
        (R g : Matrix ι ι ℂ) * jumpTwirl A X *
          (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) :
    ∀ g, ∀ X : Matrix ι ι ℂ,
      daviesGen hH γ A
          ((R g : Matrix ι ι ℂ) * X * (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) =
        (R g : Matrix ι ι ℂ) * daviesGen hH γ A X *
          (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by
  intro g
  exact unitary_davies_covariance (R g) hH γ A (hHR g) (hT g)

end DaviesPort.Covariance

end

open Matrix MFHeisGibbs DaviesMFHeis

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (R : G →* Matrix.unitaryGroup ι ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (γ : ℝ → ℝ)
    {J : Type} [Fintype J] (A : J → Matrix ι ι ℂ)
    (hHR : ∀ g, H * (R g : Matrix ι ι ℂ) = (R g : Matrix ι ι ℂ) * H)
    (hT : ∀ g, ∀ X : Matrix ι ι ℂ,
      jumpTwirl A ((R g : Matrix ι ι ℂ) * X * (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) =
        (R g : Matrix ι ι ℂ) * jumpTwirl A X *
          (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) :
    ∀ g, ∀ X : Matrix ι ι ℂ,
      daviesGen hH γ A
          ((R g : Matrix ι ι ℂ) * X * (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) =
        (R g : Matrix ι ι ℂ) * daviesGen hH γ A X *
          (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := DaviesPort.Covariance.proposition_B_2 R hH γ A hHR hT
