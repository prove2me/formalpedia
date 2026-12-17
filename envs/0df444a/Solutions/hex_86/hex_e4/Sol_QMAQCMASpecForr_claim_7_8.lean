-- Prove2me | solution 1 for QMAQCMASpecForr.claim_7_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:11:04.731531+00:00
-- url     : https://prove2.me/submissions/f92b6921-fe72-47d6-b126-0a17fe24a5ab

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical


private lemma hadamard_apply' (n : ℕ) (x y : Cube n) :
    QMAQCMASpecForr.hadamard n x y = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * sgnC x y := rfl

private lemma hadamard_ct' (n : ℕ) : (QMAQCMASpecForr.hadamard n)ᴴ = QMAQCMASpecForr.hadamard n := by
  ext x y
  rw [Matrix.conjTranspose_apply, hadamard_apply', hadamard_apply']
  have hsym : dotC y x = dotC x y := by
    unfold dotC
    have : (Finset.univ.filter fun i => y i && x i) =
        (Finset.univ.filter fun i => x i && y i) := by
      ext i
      simp [Bool.and_comm]
    rw [this]
  unfold sgnC
  rw [hsym]
  split_ifs
  · simp only [star_mul', star_neg, star_one, mul_neg, mul_one, neg_inj, star_inv₀]
    rw [Complex.star_def, Complex.conj_ofReal]
  · simp only [star_mul', star_one, mul_one, star_inv₀]
    rw [Complex.star_def, Complex.conj_ofReal]

private lemma hdh_psd' (n : ℕ) (d : Cube n → ℝ) (hd : ∀ y, 0 ≤ d y) :
    (hadamard n * Matrix.diagonal (fun y => (d y : ℂ)) * hadamard n).PosSemidef := by
  have hD : (Matrix.diagonal (fun y => (d y : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro y
    exact_mod_cast hd y
  have := hD.conjTranspose_mul_mul_same (hadamard n)
  rwa [hadamard_ct'] at this

private lemma hdh_sub' (n : ℕ) (d e : Cube n → ℝ) :
    hadamard n * Matrix.diagonal (fun y => (d y : ℂ)) * hadamard n -
      hadamard n * Matrix.diagonal (fun y => (e y : ℂ)) * hadamard n =
    hadamard n * Matrix.diagonal (fun y => ((d y - e y : ℝ) : ℂ)) * hadamard n := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext y
  push_cast
  ring

private lemma principal_sub' {ι : Type} (M N : Matrix ι ι ℂ) (Δ : Finset ι) :
    principal M Δ - principal N Δ = principal (M - N) Δ := by
  ext i j
  simp [principal]

private lemma exp_neg_le' (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  calc 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := hprod
    _ ≤ Real.exp x * (1 - x + x ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = (1 - x + x ^ 2 / 2) * Real.exp x := mul_comm _ _

/-- **Claim 7.8 (corrected: `‖A^S_[Δ]‖` → `λ_max(A^S_[Δ])`)** (proof of Lemma 7.3;
arXiv:2511.09551v2, p. 35). For every `S` and every `Δ ⊆ {0,1}^n` (including `Δ = {0,1}^n`),
`A^S_[Δ] ≼ M^S_[Δ] ≼ B^S_[Δ]`, and `λ_max(A^S_[Δ]) ≤ ‖M^S_[Δ]‖ ≤ ‖B^S_[Δ]‖`. -/
theorem solution (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (s : Fin ℓ → Cube n) (Δ : Finset (Cube n)) :
    (principal (MSfull κ s) Δ - principal (AS κ s) Δ).PosSemidef ∧
      (principal (BS κ s) Δ - principal (MSfull κ s) Δ).PosSemidef ∧
      lamMax (principal (AS κ s) Δ) ≤ opNorm (principal (MSfull κ s) Δ) ∧
      opNorm (principal (MSfull κ s) Δ) ≤ opNorm (principal (BS κ s) Δ)  := by
  have hγ : ∀ y, 0 ≤ gammaS s y := by
    intro y
    unfold gammaS
    positivity
  have hx : ∀ y, 0 ≤ κ * gammaS s y := fun y => mul_nonneg hκ0 (hγ y)
  -- the entrywise inequalities
  have hMA : ∀ y, 0 ≤ pIn κ s y - (1 / 2 + κ / 2 * gammaS s y - κ ^ 2 / 4 * gammaS s y ^ 2) := by
    intro y
    have h := exp_neg_le' (κ * gammaS s y) (hx y)
    unfold pIn
    rw [show -κ * gammaS s y = -(κ * gammaS s y) by ring]
    nlinarith [h]
  have hBM : ∀ y, 0 ≤ (1 / 2 + κ / 2 * gammaS s y) - pIn κ s y := by
    intro y
    have h := Real.add_one_le_exp (-(κ * gammaS s y))
    unfold pIn
    rw [show -κ * gammaS s y = -(κ * gammaS s y) by ring]
    nlinarith [h]
  have hMpsd : (MSfull κ s).PosSemidef := by
    unfold MSfull
    apply hdh_psd'
    intro y
    unfold pIn
    have : Real.exp (-κ * gammaS s y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hx y]
    linarith
  have h1 : (principal (MSfull κ s) Δ - principal (AS κ s) Δ).PosSemidef := by
    rw [principal_sub']
    unfold MSfull AS
    rw [hdh_sub']
    exact (hdh_psd' n _ hMA).submatrix _
  have h2 : (principal (BS κ s) Δ - principal (MSfull κ s) Δ).PosSemidef := by
    rw [principal_sub']
    unfold MSfull BS
    rw [hdh_sub']
    exact (hdh_psd' n _ hBM).submatrix _
  refine ⟨h1, h2, ?_, ?_⟩
  · -- `λ_max(A_[Δ]) ≤ ‖M_[Δ]‖`
    unfold lamMax
    refine Real.iSup_le (fun ψ' => ?_) ?_
    swap
    · unfold opNorm
      open scoped Matrix.Norms.L2Operator in exact norm_nonneg _
    obtain ⟨ψ, hψ⟩ := ψ'
    simp only
    have hle : (star ψ ⬝ᵥ (principal (AS κ s) Δ *ᵥ ψ)).re ≤
        (star ψ ⬝ᵥ (principal (MSfull κ s) Δ *ᵥ ψ)).re := by
      have := h1.re_dotProduct_nonneg ψ
      simp only [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at this
      linarith
    refine hle.trans ?_
    set M := principal (MSfull κ s) Δ
    have hψn : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ Δ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      exact hψ
    have hMv := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 ψ)
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (E := EuclideanSpace ℂ Δ) (WithLp.toLp 2 ψ)
      ((EuclideanSpace.equiv Δ ℂ).symm (M *ᵥ ψ))
    have hinner : inner ℂ (WithLp.toLp 2 ψ : EuclideanSpace ℂ Δ)
        ((EuclideanSpace.equiv Δ ℂ).symm (M *ᵥ ψ)) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hinner] at hcs
    calc (star ψ ⬝ᵥ (M *ᵥ ψ)).re ≤ ‖star ψ ⬝ᵥ (M *ᵥ ψ)‖ := Complex.re_le_norm _
      _ ≤ ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ Δ)‖ *
          ‖(EuclideanSpace.equiv Δ ℂ).symm (M *ᵥ ψ)‖ := hcs
      _ ≤ 1 * (opNorm M * 1) := by
          rw [hψn]
          gcongr
          rw [← hψn]
          exact hMv
      _ = opNorm M := by ring
  · -- `‖M_[Δ]‖ ≤ ‖B_[Δ]‖`
    have hM0 : (principal (MSfull κ s) Δ).PosSemidef := hMpsd.submatrix _
    unfold opNorm
    open scoped Matrix.Norms.L2Operator MatrixOrder in
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (Matrix.nonneg_iff_posSemidef.2 hM0)
      (Matrix.le_iff.2 h2)
