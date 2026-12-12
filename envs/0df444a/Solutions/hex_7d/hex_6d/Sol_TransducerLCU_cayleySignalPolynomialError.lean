-- Prove2me | solution 1 for TransducerLCU.cayleySignalPolynomialError
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:47:19.524695+00:00
-- url     : https://prove2.me/submissions/5d492072-ac70-4a2b-839e-f1f6d8003677

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix Polynomial TransducerLCU
open scoped Matrix.Norms.L2Operator

open Matrix Polynomial TransducerLCU
open scoped Matrix.Norms.L2Operator

private theorem cayley_scalar_signal (b : ℝ) :
    ((2 * Complex.I)⁻¹ : ℂ) *
        (star ((1 - Complex.I * (b : ℂ)) / (1 + Complex.I * (b : ℂ))) -
          (1 - Complex.I * (b : ℂ)) / (1 + Complex.I * (b : ℂ))) =
      ((2 * b / (1 + b ^ 2) : ℝ) : ℂ) := by
  have hp : (1 + Complex.I * (b : ℂ)) ≠ 0 := by
    intro h
    simpa [Complex.mul_re] using congrArg Complex.re h
  have hm : (1 - Complex.I * (b : ℂ)) ≠ 0 := by
    intro h
    simpa [Complex.mul_re] using congrArg Complex.re h
  have hreal : (1 + (b : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (1 + b ^ 2 : ℝ) ≠ 0 by positivity)
  have hi : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  simp only [Complex.star_def, map_div₀, map_sub, map_add, map_one, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  push_cast
  field_simp [hp, hm, hreal, hi]
  ring_nf
  have hcub : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; simp
  rw [hcub]
  ring

set_option maxHeartbeats 600000 in
theorem solution
    {Sys : Type} [Fintype Sys] [DecidableEq Sys] (Y : Matrix Sys Sys ℂ)
    (hY : Y.IsHermitian) (P : ℝ[X]) (ρ δ : ℝ)
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hNorm : ‖Y‖ ≤ ρ)
    (hPoly : ∀ b : ℝ, -ρ ≤ b → b ≤ ρ →
      |P.eval (2 * b / (1 + b ^ 2)) - b / (16 * ρ)| ≤ δ) :
    let V := cayley Y
    let Z := ((2 * Complex.I)⁻¹ : ℂ) • (Vᴴ - V)
    ‖aeval Z (P.map Complex.ofRealHom) - (((16 * ρ)⁻¹ : ℝ) : ℂ) • Y‖ ≤ δ := by
  classical
  dsimp only
  let V := cayley Y
  let Z := ((2 * Complex.I)⁻¹ : ℂ) • (Vᴴ - V)
  let eig : Sys → ℝ := hY.eigenvalues
  let φ : Matrix Sys Sys ℂ ≃⋆ₐ[ℂ] Matrix Sys Sys ℂ :=
    Unitary.conjStarAlgAut ℂ _ hY.eigenvectorUnitary
  let ψ : (Sys → ℂ) →ₐ[ℂ] Matrix Sys Sys ℂ :=
    φ.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom (n := Sys) (α := ℂ) ℂ)
  have hψ (x : Sys → ℂ) : ψ x = φ (Matrix.diagonal x) := rfl
  have hψNorm (x : Sys → ℂ) : ‖ψ x‖ = ‖x‖ := by
    rw [hψ]
    change ‖Unitary.conjStarAlgAut ℂ _ hY.eigenvectorUnitary (Matrix.diagonal x)‖ = _
    rw [Unitary.conjStarAlgAut_apply]
    change ‖(hY.eigenvectorUnitary : Matrix Sys Sys ℂ) * Matrix.diagonal x *
      ((star hY.eigenvectorUnitary) : Matrix Sys Sys ℂ)‖ = _
    exact (CStarRing.norm_mul_coe_unitary
      ((hY.eigenvectorUnitary : Matrix Sys Sys ℂ) * Matrix.diagonal x)
      (star hY.eigenvectorUnitary)).trans
      ((CStarRing.norm_coe_unitary_mul hY.eigenvectorUnitary (Matrix.diagonal x)).trans
        (Matrix.l2_opNorm_diagonal x))
  have hψStar (x : Sys → ℂ) : (ψ x)ᴴ = ψ (fun i => star (x i)) := by
    change star (ψ x) = _
    rw [hψ, ← map_star, hψ]
    congr 1
    exact Matrix.diagonal_conjTranspose x
  have hYeq : Y = ψ (fun i => (eig i : ℂ)) := hY.spectral_theorem
  have hLambda (i : Sys) : |eig i| ≤ ρ := by
    have hh := hNorm
    rw [hYeq, hψNorm, pi_norm_le_iff_of_nonneg hρ.le] at hh
    simpa [Complex.norm_real, Real.norm_eq_abs] using hh i
  let den (i : Sys) := 1 + Complex.I * (eig i : ℂ)
  let num (i : Sys) := 1 - Complex.I * (eig i : ℂ)
  have hden : 1 + Complex.I • Y = ψ den := by
    rw [hYeq]
    symm
    change ψ (1 + Complex.I • (fun i => (eig i : ℂ))) = _
    rw [map_add, map_one, map_smul]
  have hnum : 1 - Complex.I • Y = ψ num := by
    rw [hYeq]
    symm
    change ψ (1 - Complex.I • (fun i => (eig i : ℂ))) = _
    rw [map_sub, map_one, map_smul]
  have hdenInv : (1 + Complex.I • Y)⁻¹ = ψ (fun i => (den i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hden, ← map_mul, ← map_one ψ]
    congr 1
    funext i
    change den i * (den i)⁻¹ = 1
    apply mul_inv_cancel₀
    intro h
    simpa [den, Complex.mul_re] using congrArg Complex.re h
  let f (i : Sys) := num i / den i
  have hV : V = ψ f := by
    change (1 - Complex.I • Y) * (1 + Complex.I • Y)⁻¹ = _
    rw [hnum, hdenInv, ← map_mul]
    rfl
  let g (i : Sys) : ℝ := 2 * eig i / (1 + eig i ^ 2)
  have hZ : Z = ψ (fun i => (g i : ℂ)) := by
    change ((2 * Complex.I)⁻¹ : ℂ) • (Vᴴ - V) = _
    rw [hV, hψStar, ← map_sub, ← map_smul]
    congr 1
    funext i
    exact cayley_scalar_signal (eig i)
  have hEval :
      aeval Z (P.map Complex.ofRealHom) = ψ (fun i => ((P.eval (g i) : ℝ) : ℂ)) := by
    rw [hZ, Polynomial.aeval_algHom_apply]
    congr 1
    funext i
    rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval, Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom (g i)
  change ‖aeval Z (P.map Complex.ofRealHom) - (((16 * ρ)⁻¹ : ℝ) : ℂ) • Y‖ ≤ δ
  rw [hEval, hYeq, ← map_smul, ← map_sub, hψNorm, pi_norm_le_iff_of_nonneg hδ]
  intro i
  have hs := abs_le.mp (hLambda i)
  have hh := hPoly (eig i) hs.1 hs.2
  change ‖((P.eval (g i) : ℝ) : ℂ) - (((16 * ρ)⁻¹ : ℝ) : ℂ) * (eig i : ℂ)‖ ≤ δ
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [g, div_eq_mul_inv, mul_comm] using hh
