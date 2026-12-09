-- Prove2me | solution 1 for AgnGaussTomo.cayley_husimi_profile
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:22:49.073423+00:00
-- url     : https://prove2.me/submissions/c458851d-57cf-4b2c-9813-a58930770249

import Mathlib
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap

open Matrix
open scoped Matrix MatrixOrder

namespace AgnGaussTomo

/-- The Cayley transform of a symmetric strict contraction anticommuting with the
symplectic form is a physical pure covariance. The two positive-definiteness assumptions
express the spectral condition −I < X < I. -/
theorem cayley_pure_covariance {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Ω : Matrix ι ι ℝ) (hm : (1-X).PosDef) (hp : (1+X).PosDef) (ha : X*Ω = -(Ω*X)) :
    let W := (1-X)⁻¹ - (1/2:ℝ) • (1 : Matrix ι ι ℝ)
    W.PosDef ∧ W*Ω*W = (1/4:ℝ) • Ω := by
  let A := 1-X
  let B := 1+X
  have hA : A.PosDef := hm
  have hB : B.PosDef := hp
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hi := Matrix.nonsing_inv_mul A hdet
  have hi' := Matrix.mul_nonsing_inv A hdet
  have hb : B = (1+1)-A := by dsimp [A,B]; abel
  have hs : A⁻¹*B = A⁻¹ + A⁻¹ - 1 := by rw [hb, Matrix.mul_sub,Matrix.mul_add,hi,Matrix.mul_one]
  have ht : B*A⁻¹ = A⁻¹ + A⁻¹ - 1 := by rw [hb, Matrix.sub_mul,Matrix.add_mul,hi',Matrix.one_mul]
  have hc : Commute A⁻¹ B := hs.trans ht.symm
  have hn : (A⁻¹*B).PosSemidef := (Commute.mul_nonneg hA.inv.posSemidef.nonneg
    hB.posSemidef.nonneg hc).posSemidef
  have hpos : (A⁻¹*B).PosDef := hn.posDef_iff_isUnit.mpr (hA.inv.isUnit.mul hB.isUnit)
  have hw : A⁻¹ - (1/2:ℝ) • (1 : Matrix ι ι ℝ) = (1/2:ℝ) • (A⁻¹ * B) := by
    rw [hs, smul_sub, smul_add, ← add_smul]; norm_num
  change (A⁻¹ - (1/2:ℝ) • (1 : Matrix ι ι ℝ)).PosDef ∧ _
  change _ ∧ (A⁻¹ - (1/2:ℝ) • (1 : Matrix ι ι ℝ))*Ω*(A⁻¹ - (1/2:ℝ) • (1 : Matrix ι ι ℝ)) = _
  rw [hw]
  refine ⟨hpos.smul (by norm_num),?_⟩
  have h1 : B*Ω=Ω*A := by simp only [A,B,Matrix.add_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,ha]; abel
  have h2 : Ω*B=A*Ω := by simp only [A,B,Matrix.sub_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,ha]; abel
  have h3 : (A⁻¹*B)*Ω*(A⁻¹*B)=Ω := by
    calc
      _ = A⁻¹*(B*Ω)*(A⁻¹*B) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹*Ω*B := by rw [h1]; simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
      _ = Ω := by rw [Matrix.mul_assoc, h2,← Matrix.mul_assoc,hi,Matrix.one_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,h3]
  norm_num

end AgnGaussTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicResources BosonicLearn
section
open AgnGaussTomo
noncomputable section
private abbrev G (n : ℕ) := Fin n ⊕ Fin n

private lemma cayley_exponent {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (b r : ι → ℝ) (hm : (1-X).PosDef) :
    let M := 1-X
    let μ := Real.sqrt 2 • (M⁻¹ *ᵥ b);
    -(1/2:ℝ)*((μ - Real.sqrt 2 • r) ⬝ᵥ (M *ᵥ (μ - Real.sqrt 2 • r))) =
      -(1/2:ℝ)*(μ ⬝ᵥ (M *ᵥ μ)) + (-(r ⬝ᵥ r) + r ⬝ᵥ (X *ᵥ r) + 2 * (b ⬝ᵥ r)) := by
  let M := 1-X
  let u := M⁻¹ *ᵥ b
  have hMu : M *ᵥ u = b := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.det_pos.ne'),Matrix.one_mulVec]
  have hs : Mᵀ=M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hm.isHermitian.eq
  have huv : u ⬝ᵥ (M *ᵥ r) = b ⬝ᵥ r := by
    rw [←hMu, dotProduct_comm (M *ᵥ u) r, ←hs, Matrix.dotProduct_transpose_mulVec, hs]
  have hur : r ⬝ᵥ (M *ᵥ u) = b ⬝ᵥ r := by rw [hMu,dotProduct_comm]
  have hrr : r ⬝ᵥ (M *ᵥ r) = r ⬝ᵥ r - r ⬝ᵥ (X *ᵥ r) := by simp [M,Matrix.sub_mulVec,dotProduct_sub]
  change -(1/2:ℝ)*((√2 • u - √2 • r) ⬝ᵥ (M *ᵥ (√2 • u - √2 • r))) =
    -(1/2:ℝ)*((√2 • u) ⬝ᵥ (M *ᵥ (√2 • u))) + _
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,huv,hur,hrr]
  ring_nf
  norm_num
  ring

/-- The Husimi profile of the pure Gaussian realizing a Cayley covariance. Both
probes may be any states realizing the specified coherent Gaussian moments. -/
theorem solution {n : ℕ} (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : (Fin n ⊕ Fin n) → ℝ)
    (hm : (1-X).PosDef) (hp : (1+X).PosDef)
    (ha : let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
      X*Ω=-(Ω*X)) :
    let M := 1-X
    let W := M⁻¹ - (1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    let μ := Real.sqrt 2 • (M⁻¹ *ᵥ b)
    ∃ ρ : State (Occupation (Fin n)), IsPure ρ ∧ IsGaussianState ρ μ W ∧
      ∀ (r : (Fin n ⊕ Fin n) → ℝ) (v v₀ : State (Occupation (Fin n))),
        IsGaussianState v (Real.sqrt 2 • r) ((1/2:ℝ) • 1) → IsGaussianState v₀ 0 ((1/2:ℝ) • 1) →
        (∑' i, ∑' j, ρ.coefficients i j * v.coefficients j i).re =
          (∑' i, ∑' j, ρ.coefficients i j * v₀.coefficients j i).re *
            Real.exp (-(r ⬝ᵥ r) + r ⬝ᵥ (X *ᵥ r) + 2*(b ⬝ᵥ r)) := by
  let M := 1-X
  let W := M⁻¹-(1/2:ℝ) • (1 : Matrix (G n) (G n) ℝ)
  let μ := Real.sqrt 2 • (M⁻¹ *ᵥ b)
  let Ω : Matrix (G n) (G n) ℝ := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
  obtain ⟨hW,hw⟩ := cayley_pure_covariance X Ω hm hp ha
  obtain ⟨σ,hσ,hpure⟩ := pure_covariance_realization W hW hw
  obtain ⟨ρ,hρ⟩ := gaussianState_exists_of_le σ 0 W hσ μ W (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  refine ⟨ρ,(pure_iff_det ρ _ _ hρ).mpr ((pure_iff_det σ _ _ hσ).mp hpure), hρ,?_⟩
  intro r v v₀ hv hv₀
  have h1 := (gaussian_overlap ρ v μ _ W _ hρ hv).2.2.2.2
  have h0 := (gaussian_overlap ρ v₀ μ _ W _ hρ hv₀).2.2.2.2
  rw [h1,h0]
  have hcov : W+(1/2:ℝ) • (1 : Matrix (G n) (G n) ℝ) = M⁻¹ := sub_add_cancel _ _
  rw [hcov,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm.det_pos.ne')]
  simp only [sub_zero,Complex.ofReal_re]
  rw [show -(1/2:ℝ)*((μ-√2 • r) ⬝ᵥ (M *ᵥ (μ-√2 • r))) = _ from cayley_exponent X b r hm,
    Real.exp_add,mul_assoc]

end
end
