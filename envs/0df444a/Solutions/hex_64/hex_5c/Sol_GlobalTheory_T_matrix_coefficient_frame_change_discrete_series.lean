-- Prove2me | solution 1 for GlobalTheory.T.matrix_coefficient_frame_change_discrete_series
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:55:51.310578+00:00
-- url     : https://prove2.me/submissions/862f5ff3-d63e-41e5-85b6-c49a10edc2e5

import Mathlib
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MatrixCoefficientFrameChangeDiscreteSeries
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MatrixCoefficientFrameChangeDiscreteSeriesStatement
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_31.hex_22.Thm_GlobalTheory_TypeSum_FrameChange_prod_mem
import Theorems.hex_dd.hex_bc.Thm_GlobalTheory_TypeSum_FrameChange_smooth_map
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_TypeSum_FrameChange_symm_intertwines
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem deriv_continuousLinearMap_comp_zero {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (A : E →L[ℂ] E') (B : E' →L[ℂ] E) (hBA : ∀ x, B (A x) = x)
    (f : ℝ → E) : deriv (fun t => A (f t)) 0 = A (deriv f 0) := by
  by_cases hf : DifferentiableAt ℝ f 0
  · exact ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf.hasDerivAt).deriv
  · have hg : ¬ DifferentiableAt ℝ (fun t => A (f t)) 0 := by
      intro h
      apply hf
      have h2 := (B.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) h
      have heq : f = (B.restrictScalars ℝ) ∘ fun t => A (f t) := by
        funext t
        simp [hBA]
      rw [heq]
      exact h2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, map_zero]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem exp_smul_mem_UJset' {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ UJset ε := by
  have hX' : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := hX
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := Formalism.REAL.Jm_mul_self ε
  have hJinv : (Formalism.REAL.Jm ε)⁻¹ = Formalism.REAL.Jm ε := Matrix.inv_eq_left_inv hJJ
  have hJu : IsUnit (Formalism.REAL.Jm ε) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hJJ)
  have hXh : Xᴴ = -(Formalism.REAL.Jm ε * X * Formalism.REAL.Jm ε) := by
    have h1 : Xᴴ * Formalism.REAL.Jm ε = -(Formalism.REAL.Jm ε * X) := eq_neg_of_add_eq_zero_left hX'
    calc Xᴴ = Xᴴ * Formalism.REAL.Jm ε * Formalism.REAL.Jm ε := by rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
      _ = -(Formalism.REAL.Jm ε * X * Formalism.REAL.Jm ε) := by rw [h1, Matrix.neg_mul]
  have hYh : (t • X)ᴴ = Formalism.REAL.Jm ε * (-(t • X)) * (Formalism.REAL.Jm ε)⁻¹ := by
    rw [Matrix.conjTranspose_smul, star_trivial, hXh, hJinv]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have hEu : IsUnit (NormedSpace.exp (t • X)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  show (NormedSpace.exp (t • X))ᴴ * Formalism.REAL.Jm ε * NormedSpace.exp (t • X) = Formalism.REAL.Jm ε
  rw [← Matrix.exp_conjTranspose, hYh, Matrix.exp_conj _ _ hJu, hJinv, Matrix.exp_neg]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε), hJJ, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ hEu, Matrix.mul_one]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
theorem dRep_map (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ w, U (σ' g w) = σ g (U w)) {X : Mx n}
    (hX : X ∈ lieSet ε) (w : H') : dRep σ X (U w) = U (dRep σ' X w) := by
  show deriv (fun t : ℝ => σ (NormedSpace.exp (t • X)) (U w)) 0 =
    U (deriv (fun t : ℝ => σ' (NormedSpace.exp (t • X)) w) 0)
  have e : (fun t : ℝ => σ (NormedSpace.exp (t • X)) (U w)) =
      fun t => (U.toContinuousLinearEquiv : H' →L[ℂ] H) (σ' (NormedSpace.exp (t • X)) w) := by
    funext t
    exact (hU _ (exp_smul_mem_UJset' hX t) w).symm
  rw [e]
  exact deriv_continuousLinearMap_comp_zero _ (U.symm.toContinuousLinearEquiv : H →L[ℂ] H') (fun x => U.symm_apply_apply x) _
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
theorem word_map (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ w, U (σ' g w) = σ g (U w)) (l : List (Mx n))
    (hl : ∀ X ∈ l, X ∈ lieSet ε) (w : H') : l.foldr (dRep σ) (U w) = U (l.foldr (dRep σ') w) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun Y hY => hl Y (List.mem_cons_of_mem _ hY)), dRep_map U hU (hl X (by simp))]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
theorem sobNorm_map (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ w, U (σ' g w) = σ g (U w))
    {S : List (List (Mx n))} (hS : ∀ l ∈ S, ∀ X ∈ l, X ∈ lieSet ε) (w : H') :
    (S.map fun l => ‖l.foldr (dRep σ) (U w)‖).sum = (S.map fun l => ‖l.foldr (dRep σ') w‖).sum := by
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [word_map U hU l (hS l hl), LinearIsometryEquiv.norm_map]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
theorem sobCont_map (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ w, U (σ' g w) = σ g (U w)) {ℓ : H' →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lieSet ε) σ' ℓ) :
    Sobolev₂ (lieSet ε) σ (ℓ ∘ₗ (U.symm.toLinearEquiv : H →ₗ[ℂ] H')) := by
  obtain ⟨S, C, hS, hb⟩ := hℓ
  refine ⟨S, C, hS, fun w hw => ?_⟩
  have hw' : SmoothVec (lieSet ε) σ' (U.symm w) := smooth_map U.symm (symm_intertwines U hU) hw
  have h1 := hb (U.symm w) hw'
  have e := sobNorm_map U hU hS (U.symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at e
  show ‖ℓ (U.symm w)‖ ≤ _
  rw [e]
  exact h1
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem mul_inv_mem_UJset_of_conjTranspose_Jm_eq {P P' G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hG : Pᴴ * Formalism.REAL.Jm ε * P = G) (hG' : P'ᴴ * Formalism.REAL.Jm ε * P' = G) : P' * P⁻¹ ∈ UJset ε := by
  have hd := (Matrix.isUnit_iff_isUnit_det P).mp hP
  show (P' * P⁻¹)ᴴ * Formalism.REAL.Jm ε * (P' * P⁻¹) = Formalism.REAL.Jm ε
  rw [Matrix.conjTranspose_mul]
  calc _ = (P⁻¹)ᴴ * (P'ᴴ * Formalism.REAL.Jm ε * P') * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (P⁻¹)ᴴ * (Pᴴ * Formalism.REAL.Jm ε * P) * P⁻¹ := by rw [hG', hG]
    _ = (P * P⁻¹)ᴴ * Formalism.REAL.Jm ε * (P * P⁻¹) := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Formalism.REAL.Jm ε := by rw [Matrix.mul_nonsing_inv _ hd]; simp
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem mul_mem_UH_Hpk' {a b : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ UJset ε) (hb : b ∈ UJset ε) :
    a * b ∈ UJset ε := by
  have ha' : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
  have hb' : bᴴ * Formalism.REAL.Jm ε * b = Formalism.REAL.Jm ε := hb
  show (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = Formalism.REAL.Jm ε
  rw [Matrix.conjTranspose_mul]
  calc _ = bᴴ * (aᴴ * Formalism.REAL.Jm ε * a) * b := by simp only [Matrix.mul_assoc]
    _ = Formalism.REAL.Jm ε := by rw [ha', hb']
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem mul_mul_mem_lieSet_of_mem_UJset_of_mem_lieSet {Q R X : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ UJset ε) (hR : R ∈ UJset ε)
    (hQR : Q * R = 1) (hRQ : R * Q = 1) (hX : X ∈ lieSet ε) : R * X * Q ∈ lieSet ε := by
  have hQ' : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε := hQ
  have hR' : Rᴴ * Formalism.REAL.Jm ε * R = Formalism.REAL.Jm ε := hR
  have hX' : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := hX
  have e1 : Rᴴ * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * Q := by
    calc Rᴴ * Formalism.REAL.Jm ε = Rᴴ * Formalism.REAL.Jm ε * (R * Q) := by rw [hRQ, Matrix.mul_one]
      _ = (Rᴴ * Formalism.REAL.Jm ε * R) * Q := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε * Q := by rw [hR']
  have e2 : Formalism.REAL.Jm ε * R = Qᴴ * Formalism.REAL.Jm ε := by
    calc Formalism.REAL.Jm ε * R = (Qᴴ * Formalism.REAL.Jm ε * Q) * R := by rw [hQ']
      _ = Qᴴ * Formalism.REAL.Jm ε * (Q * R) := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * Formalism.REAL.Jm ε := by rw [hQR, Matrix.mul_one]
  show (R * X * Q)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (R * X * Q) = 0
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc _ = Qᴴ * (Xᴴ * (Rᴴ * Formalism.REAL.Jm ε)) + (Formalism.REAL.Jm ε * R) * X * Q := by
        simp only [Matrix.mul_assoc]
    _ = Qᴴ * (Xᴴ * (Formalism.REAL.Jm ε * Q)) + Qᴴ * Formalism.REAL.Jm ε * X * Q := by rw [e1, e2]
    _ = Qᴴ * (Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X) * Q := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hX', Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem mul_exp_smul_mul_eq_exp_smul_conj {Q R : Matrix (Fin n) (Fin n) ℂ} (hQR : Q * R = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    R * NormedSpace.exp (t • X) * Q = NormedSpace.exp (t • (R * X * Q)) := by
  have hRi : R⁻¹ = Q := Matrix.inv_eq_left_inv hQR
  have hRu : IsUnit R := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hQR)
  rw [show t • (R * X * Q) = R * (t • X) * R⁻¹ by rw [hRi, Matrix.mul_smul, Matrix.smul_mul],
    Matrix.exp_conj _ _ hRu, hRi]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem mul_list_prod_mul_eq_prod_map_conj {Q R : Matrix (Fin n) (Fin n) ℂ} (hQR : Q * R = 1) (hRQ : R * Q = 1)
    (l : List (Matrix (Fin n) (Fin n) ℂ)) : R * l.prod * Q = (l.map fun a => R * a * Q).prod := by
  induction l with
  | nil => simp [hRQ]
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q R, hQR, Matrix.one_mul]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem mul_prod_ofFn_exp_smul_mul_eq_prod_exp_smul_conj {Q R : Matrix (Fin n) (Fin n) ℂ} (hQR : Q * R = 1) (hRQ : R * Q = 1) {k : ℕ}
    (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ) (t : Fin k → ℝ) :
    R * (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod * Q =
      (List.ofFn fun i => NormedSpace.exp (t i • (R * Xs i * Q))).prod := by
  rw [mul_list_prod_mul_eq_prod_map_conj hQR hRQ, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => mul_exp_smul_mul_eq_exp_smul_conj hQR (Xs i) (t i)))
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem smoothVec_translate_of_smoothVec (hσ : IsURepOn (UJset ε) σ) {Q R : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ UJset ε) (hR : R ∈ UJset ε) (hQR : Q * R = 1) (hRQ : R * Q = 1) {v : H}
    (hv : SmoothVec (lieSet ε) σ v) : SmoothVec (lieSet ε) σ (σ Q v) := by
  intro k Xs hXs
  have hXs' : ∀ i, R * Xs i * Q ∈ lieSet ε := fun i => mul_mul_mem_lieSet_of_mem_UJset_of_mem_lieSet hQ hR hQR hRQ (hXs i)
  have h := hv k (fun i => R * Xs i * Q) hXs'
  have e : (fun t : Fin k → ℝ => σ ((List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod) (σ Q v)) =
      fun t => ((σ Q).restrictScalars ℝ)
        (σ ((List.ofFn fun i => NormedSpace.exp (t i • (R * Xs i * Q))).prod) v) := by
    funext t
    rw [← mul_prod_ofFn_exp_smul_mul_eq_prod_exp_smul_conj hQR hRQ Xs t]
    have hA := prod_mem hXs t
    set A := (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod with hAdef
    have hB := mul_mem_UH_Hpk' (mul_mem_UH_Hpk' hR hA) hQ
    have hm : A * Q = Q * (R * A * Q) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQR, Matrix.one_mul]
    calc σ A (σ Q v) = σ (A * Q) v := by rw [hσ.1.2 _ hA _ hQ]; rfl
      _ = σ (Q * (R * A * Q)) v := by rw [hm]
      _ = σ Q (σ (R * A * Q) v) := by rw [hσ.1.2 _ hQ _ hB]; rfl
  rw [e]
  exact ((σ Q).restrictScalars ℝ).contDiff.comp h
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem dRep_apply_translate_eq_translate_dRep_conj (hσ : IsURepOn (UJset ε) σ) {Q R : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ UJset ε) (hR : R ∈ UJset ε) (hQR : Q * R = 1) (hRQ : R * Q = 1) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieSet ε) (x : H) : dRep σ X (σ Q x) = σ Q (dRep σ (R * X * Q) x) := by
  show deriv (fun t : ℝ => σ (NormedSpace.exp (t • X)) (σ Q x)) 0 =
    σ Q (deriv (fun t : ℝ => σ (NormedSpace.exp (t • (R * X * Q))) x) 0)
  have e : (fun t : ℝ => σ (NormedSpace.exp (t • X)) (σ Q x)) =
      fun t => σ Q (σ (NormedSpace.exp (t • (R * X * Q))) x) := by
    funext t
    have hA := exp_smul_mem_UJset' hX t
    have hB := mul_mem_UH_Hpk' (mul_mem_UH_Hpk' hR hA) hQ
    have hm : NormedSpace.exp (t • X) * Q = Q * (R * NormedSpace.exp (t • X) * Q) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQR, Matrix.one_mul]
    rw [← mul_exp_smul_mul_eq_exp_smul_conj hQR X t]
    calc σ (NormedSpace.exp (t • X)) (σ Q x) = σ (NormedSpace.exp (t • X) * Q) x := by
          rw [hσ.1.2 _ hA _ hQ]; rfl
      _ = σ (Q * (R * NormedSpace.exp (t • X) * Q)) x := by rw [hm]
      _ = σ Q (σ (R * NormedSpace.exp (t • X) * Q) x) := by rw [hσ.1.2 _ hQ _ hB]; rfl
  rw [e]
  refine deriv_continuousLinearMap_comp_zero (σ Q) (σ R) (fun y => ?_) _
  rw [show σ R (σ Q y) = ((σ R).comp (σ Q)) y from rfl, ← hσ.1.2 _ hR _ hQ, hRQ, hσ.1.1]
  rfl
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem foldr_dRep_translate_eq_translate_foldr_conj (hσ : IsURepOn (UJset ε) σ) {Q R : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ UJset ε) (hR : R ∈ UJset ε) (hQR : Q * R = 1) (hRQ : R * Q = 1)
    (l : List (Matrix (Fin n) (Fin n) ℂ)) (hl : ∀ X ∈ l, X ∈ lieSet ε) (x : H) :
    l.foldr (dRep σ) (σ Q x) = σ Q ((l.map fun X => R * X * Q).foldr (dRep σ) x) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [ih (fun Y hY => hl Y (List.mem_cons_of_mem _ hY)),
      dRep_apply_translate_eq_translate_dRep_conj hσ hQ hR hQR hRQ (hl X (by simp))]
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
private theorem sobCont_comp_translate_of_sobCont (hσ : IsURepOn (UJset ε) σ) {Q R : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ UJset ε) (hR : R ∈ UJset ε) (hQR : Q * R = 1) (hRQ : R * Q = 1) {ℓ : H →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lieSet ε) σ ℓ) : Sobolev₂ (lieSet ε) σ (ℓ ∘ₗ (σ Q : H →ₗ[ℂ] H)) := by
  obtain ⟨S, C, hS, hb⟩ := hℓ
  refine ⟨S.map (List.map fun X => R * X * Q), C, ?_, fun w hw => ?_⟩
  · intro l hl X hX
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    exact mul_mul_mem_lieSet_of_mem_UJset_of_mem_lieSet hQ hR hQR hRQ (hS l₀ hl₀ Y hY)
  · have h1 := hb (σ Q w) (smoothVec_translate_of_smoothVec hσ hQ hR hQR hRQ hw)
    have e : (S.map fun l => ‖l.foldr (dRep σ) (σ Q w)‖).sum =
        ((S.map (List.map fun X => R * X * Q)).map fun l => ‖l.foldr (dRep σ) w‖).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro l hl
      simp only [Function.comp_apply]
      rw [foldr_dRep_translate_eq_translate_foldr_conj hσ hQ hR hQR hRQ l (hS l hl), hσ.2.1 Q hQ]
    show ‖ℓ (σ Q w)‖ ≤ _
    rw [← e]
    exact h1
end GlobalTheory.TypeSum.FrameChange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
theorem coef_frame_change : GlobalTheory.Published.DiscreteSeriesUpqUnique → ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ),
    Formalism.QuantumDeterminants.IsHCParam lam →
    ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')),
    IsDS ε lam σ → IsDS ε lam σ' →
    ∀ (P P' G : Matrix (Fin n) (Fin n) ℂ), IsUnit P → IsUnit P' → Pᴴ * Formalism.REAL.Jm ε * P = G →
      P'ᴴ * Formalism.REAL.Jm ε * P' = G →
    ∀ (F : Matrix (Fin n) (Fin n) ℂ → ℂ) (ℓ : H' →ₗ[ℂ] ℂ) (v : H'), Sobolev₂ (GlobalTheory.SmoothGlob.lieSet ε) σ' ℓ →
      SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) σ' v → (∀ y ∈ UJset ε, F (P'⁻¹ * y * P') = ℓ (σ' y v)) →
    ∃ (ℓ' : H →ₗ[ℂ] ℂ) (v' : H), Sobolev₂ (GlobalTheory.SmoothGlob.lieSet ε) σ ℓ' ∧
      SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) σ v' ∧ ∀ y ∈ UJset ε, F (P⁻¹ * y * P) = ℓ' (σ y v') := by
  intro hDS n ε lam hlam H H' _ _ _ _ σ σ' hσ hσ' P P' G hP hP' hG hG' F ℓ v hℓ hv hF
  obtain ⟨U, hU⟩ := hDS n ε lam hlam H' H σ' σ hσ' hσ
  have hdP := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hdP' := (Matrix.isUnit_iff_isUnit_det P').mp hP'
  have hQ : P' * P⁻¹ ∈ UJset ε := mul_inv_mem_UJset_of_conjTranspose_Jm_eq hP hG hG'
  have hR : P * P'⁻¹ ∈ UJset ε := mul_inv_mem_UJset_of_conjTranspose_Jm_eq hP' hG' hG
  have hQR : P' * P⁻¹ * (P * P'⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hdP, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hdP']
  have hRQ : P * P'⁻¹ * (P' * P⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P'⁻¹ P', Matrix.nonsing_inv_mul _ hdP', Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hdP]
  have hσ'U : IsURepOn (UJset ε) σ' := hσ'.2.2.1
  refine ⟨(ℓ ∘ₗ (σ' (P' * P⁻¹) : H' →ₗ[ℂ] H')) ∘ₗ (U.symm.toLinearEquiv : H →ₗ[ℂ] H'),
    U (σ' (P * P'⁻¹) v), ?_, ?_, ?_⟩
  · exact sobCont_map U hU (sobCont_comp_translate_of_sobCont hσ'U hQ hR hQR hRQ hℓ)
  · exact smooth_map U hU (smoothVec_translate_of_smoothVec hσ'U hR hQ hRQ hQR hv)
  · intro y hy
    have hy' : P' * P⁻¹ * y * (P * P'⁻¹) ∈ UJset ε := mul_mem_UH_Hpk' (mul_mem_UH_Hpk' hQ hy) hR
    have hm : P'⁻¹ * (P' * P⁻¹ * y * (P * P'⁻¹)) * P' = P⁻¹ * y * P := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P'⁻¹ P', Matrix.nonsing_inv_mul _ hdP', Matrix.one_mul, Matrix.mul_one]
    rw [← hm, hF _ hy']
    show ℓ (σ' (P' * P⁻¹ * y * (P * P'⁻¹)) v) =
      ℓ (σ' (P' * P⁻¹) (U.symm (σ y (U (σ' (P * P'⁻¹) v)))))
    rw [symm_intertwines U hU y hy, LinearIsometryEquiv.symm_apply_apply,
      hσ'U.1.2 _ (mul_mem_UH_Hpk' hQ hy) _ hR, hσ'U.1.2 _ hQ _ hy]
    rfl
end GlobalTheory.TypeSum.FrameChange
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.DiscreteSeriesUpqUnique → ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ),
    Formalism.QuantumDeterminants.IsHCParam lam →
    ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')),
    IsDS ε lam σ → IsDS ε lam σ' →
    ∀ (P P' G : Matrix (Fin n) (Fin n) ℂ), IsUnit P → IsUnit P' → Pᴴ * Formalism.REAL.Jm ε * P = G →
      P'ᴴ * Formalism.REAL.Jm ε * P' = G →
    ∀ (F : Matrix (Fin n) (Fin n) ℂ → ℂ) (ℓ : H' →ₗ[ℂ] ℂ) (v : H'), Sobolev₂ (GlobalTheory.SmoothGlob.lieSet ε) σ' ℓ →
      SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) σ' v → (∀ y ∈ UJset ε, F (P'⁻¹ * y * P') = ℓ (σ' y v)) →
    ∃ (ℓ' : H →ₗ[ℂ] ℂ) (v' : H), Sobolev₂ (GlobalTheory.SmoothGlob.lieSet ε) σ ℓ' ∧
      SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) σ v' ∧ ∀ y ∈ UJset ε, F (P⁻¹ * y * P) = ℓ' (σ y v') := by
  first | exact @GlobalTheory.TypeSum.FrameChange.coef_frame_change | exact GlobalTheory.TypeSum.FrameChange.coef_frame_change | (intros; apply GlobalTheory.TypeSum.FrameChange.coef_frame_change <;> assumption)
