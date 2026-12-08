-- Prove2me | solution 1 for AgnGaussTomo.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T20:48:11.484771+00:00
-- url     : https://prove2.me/submissions/7bf1eb3b-e753-4e64-9c79-d4fe02acf092

import Mathlib
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_2b.hex_bc.Def_AgnGaussTomo_IsWilliamson
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace AgnGaussTomo
noncomputable section
namespace Unsqueeze

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Write a positive covariance and its inverse in the same orthonormal eigenbasis. -/
private theorem inverse_coordinates (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ (e : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ) (a : ι → ℝ),
      (∀ i, 0 < a i) ∧ e A = diagonal a ∧ e A⁻¹ = diagonal (fun i => (a i)⁻¹) ∧
      (∀ X, opNorm (e X) = opNorm X) ∧ (∀ X, (e X).PosSemidef ↔ X.PosSemidef) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  let a := hA.isHermitian.eigenvalues
  have ha (i) : 0 < a i := hA.eigenvalues_pos i
  have hdiag : e A = diagonal a := by
    simpa [e,u,a] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨e, a, ha, hdiag, ?_, ?_, ?_⟩
  · have hL : e A * e A⁻¹ = 1 := by
      rw [← map_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), map_one]
    have hR : e A * diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [hdiag, diagonal_mul_diagonal]; simp [(ha _).ne']
    exact Matrix.right_inv_eq_right_inv hL hR
  · intro X
    change ‖e X‖ = ‖X‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  · intro X
    rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => by simpa using map_nonneg e.symm h, fun h => map_nonneg e h⟩

/-- A positive covariance dominates the identity after scaling by the inverse norm. -/
private theorem identity_le_invNorm_smul (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    1 ≤ opNorm A⁻¹ • A := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  apply le_iff.mpr
  apply (hp _).mp
  rw [map_sub, map_smul, map_one, hA']
  have hnorm : opNorm A⁻¹ = ‖fun i => (a i)⁻¹‖ := by
    rw [← hn A⁻¹, hi]; exact l2_opNorm_diagonal _
  rw [← diagonal_one (n := ι), ← diagonal_smul, diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  have h := norm_le_pi_norm (fun j => (a j)⁻¹) i
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha _)), ← hnorm] at h
  simpa [Pi.smul_apply, smul_eq_mul] using
    (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ (ha i)).mp h))

/-- The Loewner comparison with its inverse gives a square-root bound on the norm. -/
private theorem invNorm_le_sqrt (A : Matrix ι ι ℝ) (hA : A.PosDef) (c : ℝ)
    (h : A⁻¹ ≤ c • A) : opNorm A⁻¹ ≤ Real.sqrt c := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  have H := (hp _).mpr (le_iff.mp h)
  rw [map_sub, map_smul, hA', hi, ← diagonal_smul, diagonal_sub] at H
  rw [← hn A⁻¹, hi]
  change ‖diagonal (fun i => (a i)⁻¹)‖ ≤ Real.sqrt c
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hs := H.diag_nonneg (i := i)
  simp only [diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, sub_nonneg] at hs
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha i))]
  apply Real.le_sqrt_of_sq_le
  have hmul := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (ha i).le)
  simpa [sq, mul_assoc, (ha i).ne'] using hmul

private def ungroupIdx {n : ℕ} (i : InterleavedQuadrature (Fin n)) : Fin n ⊕ Fin n :=
  if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1

private theorem group_ungroup {n : ℕ} (i : InterleavedQuadrature (Fin n)) :
    groupIdx (ungroupIdx i) = i := by
  rcases i with ⟨i,k⟩
  fin_cases k <;> rfl

private theorem gaussian_physical {n : ℕ} (V : OscillatorCovariance (Fin n))
    (hV : ∃ (τ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ),
      GaussianAt τ.coefficients m V) :
    V.PosDef ∧ (grouped V).PosDef ∧
    (grouped V)⁻¹ ≤ (J (Fin n) ℝ)ᵀ * grouped V * J (Fin n) ℝ := by
  obtain ⟨τ,m,hτ⟩ := hV
  let X := grouped V
  let Y := (1 / 2 : ℝ) • X
  let μ := fun i => m (groupIdx i)
  have hg : BosonicLearn.IsGaussianState τ μ Y := by
    change GaussianAt τ.coefficients (fun i => μ (ungroupIdx i))
      (fun i j => 2 * Y (ungroupIdx i) (ungroupIdx j))
    simpa only [μ, Y, X, grouped, Matrix.smul_apply, smul_eq_mul, group_ungroup,
      ← mul_assoc, show (2:ℝ) * (1/2) = 1 from by norm_num, one_mul] using hτ
  have hY := (BosonicResources.gaussian_overlap τ τ μ μ Y Y hg hg).1
  have hXY : (2 : ℝ) • Y = X := by simp [Y, smul_smul]
  have hX : X.PosDef := hXY ▸ hY.smul (show (0:ℝ)<2 by norm_num)
  have hVp : V.PosDef := by
    have h := hX.submatrix (Function.LeftInverse.injective (fun i => group_ungroup i))
    convert h using 1
    ext i j; change V i j = V (groupIdx (ungroupIdx i)) (groupIdx (ungroupIdx j))
    rw [group_ungroup,group_ungroup]
  refine ⟨hVp, hX, ?_⟩
  let K := J (Fin n) ℝ
  have homega : (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0) = -K := by
    dsimp [K,J]; rw [fromBlocks_neg]; simp
  have hi : Y⁻¹ = (2 : ℝ) • X⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [Y, smul_smul,
      Matrix.nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX.isUnit)]
  have hunc := BosonicResources.gaussian_covariance_uncertainty τ μ Y hg
  change (Y - (1/4:ℝ) • ((fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0)ᵀ *
    Y⁻¹ * (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0))).PosSemidef at hunc
  rw [homega, hi] at hunc
  have hraw : (X - Kᵀ * X⁻¹ * K).PosSemidef := by
    convert (hunc.smul (show 0 ≤ (2:ℝ) by norm_num)) using 1
    simp only [smul_sub, hXY, transpose_neg, neg_mul, mul_neg,
      mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hk : K*K = -1 := J_squared (Fin n) ℝ
  have hkt : Kᵀ*Kᵀ = -1 := by rw [show Kᵀ = -K from J_transpose _ _, neg_mul_neg,hk]
  apply le_iff.mpr
  change (Kᵀ * X * K - X⁻¹).PosSemidef
  convert hraw.conjTranspose_mul_mul_same K using 1
  rw [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul]
  congr 1
  calc X⁻¹ = (Kᵀ * Kᵀ) * X⁻¹ * (K * K) := by rw [hk,hkt]; simp
       _ = _ := by noncomm_ring


omit [DecidableEq ι] in
private theorem congruence_le (P : Matrix ι ι ℝ) {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    Pᵀ*A*P ≤ Pᵀ*B*P := by
  apply le_iff.mpr
  simpa only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul] using
    (le_iff.mp h).conjTranspose_mul_mul_same P

private theorem grouped_mono {n : ℕ} {A B : OscillatorCovariance (Fin n)} (h : A ≤ B) :
    grouped A ≤ grouped B :=
  le_iff.mpr ((le_iff.mp h).submatrix groupIdx)

private theorem diagonal_J {n : ℕ} (d : Fin n → ℝ) :
    (J (Fin n) ℝ)ᵀ * diagonal (Sum.elim d d) * J (Fin n) ℝ = diagonal (Sum.elim d d) := by
  rw [← fromBlocks_diagonal, J_transpose, J]
  simp only [fromBlocks_neg, fromBlocks_multiply, neg_zero, neg_neg, zero_mul, mul_zero,
    zero_add, add_zero, one_mul, mul_one, neg_mul, mul_neg]

end Unsqueeze
end
end AgnGaussTomo

open AgnGaussTomo AgnGaussTomo.Unsqueeze

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (V Vhat : OscillatorCovariance (Fin n))
    (hV : ∃ (τ : State (Occupation (Fin n))) (d : InterleavedQuadrature (Fin n) → ℝ),
      GaussianAt τ.coefficients d V)
    (hsymm : Vhat.transpose = Vhat) (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hlow : (Vhat - V).PosSemidef)
    (hup : ((2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V)).PosSemidef)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (d : Fin n → ℝ)
    (hW : IsWilliamson (grouped Vhat) S d) :
    opNorm ((S⁻¹ * grouped V * (S⁻¹).transpose)⁻¹) ≤
      Real.sqrt (1 + 2 * ζ / (1 - ζ) * (opNorm V⁻¹ + 1)) := by
  let t := 2 * ζ / (1 - ζ)
  have ht : 0 ≤ t := div_nonneg (by positivity) (sub_nonneg.mpr hζ1.le)
  let c := 1 + t * (opNorm V⁻¹ + 1)
  let X := grouped V
  let D := diagonal (Sum.elim d d)
  let K := J (Fin n) ℝ
  let W := S⁻¹ * X * (S⁻¹)ᵀ
  obtain ⟨hVpos,hX,hphys⟩ := gaussian_physical V hV
  obtain ⟨hS,_,hdecomp⟩ := hW
  have hdet := SymplecticGroup.symplectic_det hS
  have hsL := Matrix.nonsing_inv_mul S hdet
  have hsR := Matrix.mul_nonsing_inv S hdet
  have hstR : Sᵀ * (S⁻¹)ᵀ = 1 := by rw [← transpose_mul,hsL,transpose_one]
  have hWpos : W.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hX.mul_mul_conjTranspose_same (B := S⁻¹) (vecMul_injective_of_isUnit
        (Matrix.isUnit_nonsing_inv_iff.mpr (S.isUnit_iff_isUnit_det.mpr hdet)))
  have hWi : W⁻¹ = Sᵀ * X⁻¹ * S := by
    simp only [W, Matrix.mul_inv_rev, ← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ hdet,
      mul_assoc]
  -- In the Williamson coordinates the estimated diagonal bounds the true inverse from above.
  have hK := (SymplecticGroup.mem_iff'.mp hS)
  change Sᵀ * K * S = K at hK
  have hlow' : X ≤ grouped Vhat := grouped_mono (le_iff.mpr hlow)
  have hWiD : W⁻¹ ≤ D := by
    rw [hWi]
    calc Sᵀ * X⁻¹ * S ≤ Sᵀ * (Kᵀ * grouped Vhat * K) * S :=
           congruence_le S (hphys.trans (congruence_le K hlow'))
         _ = (Sᵀ*K*S)ᵀ * D * (Sᵀ*K*S) := by
           rw [hdecomp]; simp only [transpose_mul,transpose_transpose,D]; noncomm_ring
         _ = D := by rw [hK]; exact diagonal_J d
  -- First turn the additive error on V+I into a relative error on V.
  have hupper : Vhat ≤ c • V := by
    have h0 : Vhat - V ≤ t • (V + 1) := le_iff.mpr hup
    have hId := identity_le_invNorm_smul V hVpos
    calc Vhat = V + (Vhat - V) := by abel
         _ ≤ V + t • (V + 1) := add_le_add le_rfl h0
         _ ≤ V + t • (V + opNorm V⁻¹ • V) :=
           add_le_add le_rfl (smul_le_smul_of_nonneg_left (add_le_add le_rfl hId) ht)
         _ = c • V := by dsimp only [c]; module
  have hDW : D ≤ c • W := by
    have H := congruence_le (S⁻¹)ᵀ (grouped_mono hupper)
    rw [transpose_transpose,hdecomp] at H
    have hleft : S⁻¹ * (S * D * Sᵀ) * (S⁻¹)ᵀ = D := by
      calc _ = (S⁻¹*S) * D * (Sᵀ*(S⁻¹)ᵀ) := by noncomm_ring
           _ = D := by rw [hsL,hstR,one_mul,mul_one]
    change S⁻¹ * (S * D * Sᵀ) * (S⁻¹)ᵀ ≤ S⁻¹ * (c • X) * (S⁻¹)ᵀ at H
    simpa only [hleft, mul_smul_comm, smul_mul_assoc] using H
  exact invNorm_le_sqrt W hWpos c (hWiD.trans hDW)
