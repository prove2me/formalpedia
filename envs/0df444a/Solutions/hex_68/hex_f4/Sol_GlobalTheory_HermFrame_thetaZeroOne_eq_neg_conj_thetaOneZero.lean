-- Prove2me | solution 1 for GlobalTheory.HermFrame.thetaZeroOne_eq_neg_conj_thetaOneZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:26.970132+00:00
-- url     : https://prove2.me/submissions/94d19115-d788-4beb-addb-6f894a2463bd

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_1d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneSkewConj
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_f8.hex_bc.Thm_GlobalTheory_HermFrame_conn_comp_holo
import Theorems.hex_61.hex_8e.Thm_GlobalTheory_HermFrame_mdel_conjTranspose
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_HermFrame_mdel_transpose
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HermFrame
namespace GlobalTheory.HermFrame
theorem _root_.solution :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, ∀ k l η,
      thetaZeroOne e y η k l = -conj (thetaOneZero H π e y η l k) := by
  intro E _ _ _ _ _ ι _ n U H Y π A e hH hA he y hy k l η
  have hY := hA.isOpen.mem_nhds hy
  have hπ : ContDiffAt ℂ ∞ π y := hA.hol_proj.contDiffAt hY
  have hπd : DifferentiableAt ℂ π y := hπ.differentiableAt (by simp)
  have hπr : ContDiffAt ℝ 1 π y := (hπ.restrict_scalars ℝ).of_le (by norm_cast)
  have hH1 : MContDiffAt 1 H (π y) := hH.isHermFrame.one (hA.mapsTo hy)
  have hu : IsUnit (H (π y)).det := hH.isHermFrame.isUnit _ (hA.mapsTo hy)
  have hK : MContDiffAt 1 (fun x => H (π x)) y := fun a b => (hH1 a b).comp y hπr
  have he1 : MContDiffAt 1 e y := fun a b =>
    ((he.smooth a b).contDiffAt hY).of_le (by norm_cast)
  have hone : ∀ x ∈ Y, (e x)ᵀ * H (π x) * (e x)ᴴᵀ = 1 := fun x hx => by
    ext a b
    rw [Matrix.one_apply, ← he.unitary x hx a b, form_eq_sum, Finset.sum_comm]
    simp [mul_apply, Finset.sum_mul]
  have heu : IsUnit (e y).det := by
    have h := congrArg det (hone y hy)
    rw [det_mul, det_mul, det_transpose, det_one, mul_assoc] at h
    exact IsUnit.of_mul_eq_one _ h
  have h := mdel_mul (he1.transpose.mul hK) he1.conjTranspose.transpose η
  rw [mdel_congr (B := fun _ => 1) (Filter.mem_of_superset hY hone), mdel_const,
    mdel_mul he1.transpose hK, mdel_transpose (fun x => (e x)ᴴ), mdel_conjTranspose,
    mdel_transpose, ← conn_transpose_mul (H := fun x => H (π x)) hu,
    conn_comp_holo hH1 hπd] at h
  have hS : mdbar e y η = e y * thetaZeroOne e y η := by
    rw [thetaZeroOne, mul_nonsing_inv_cancel_left _ _ heu]
  have hT : mdel e y η =
      e y * thetaOneZero H π e y η - conn H (π y) (fderiv ℂ π y η) * e y := by
    rw [thetaOneZero, mul_nonsing_inv_cancel_left _ _ heu, add_sub_cancel_right]
  have h2 : (thetaZeroOne e y η)ᴴᵀ + (thetaOneZero H π e y η)ᵀ = 0 := by
    have h3 : (e y)ᵀ * H (π y) * (e y)ᴴᵀ * (thetaZeroOne e y η)ᴴᵀ +
        (thetaOneZero H π e y η)ᵀ * ((e y)ᵀ * H (π y) * (e y)ᴴᵀ) = 0 := by
      rw [h, hS, hT]
      simp only [conjTranspose_mul, transpose_mul, transpose_sub]
      noncomm_ring
    rwa [hone y hy, Matrix.one_mul, Matrix.mul_one] at h3
  have h4 := congrArg conj (congrFun (congrFun h2 k) l)
  simp only [Matrix.add_apply, transpose_apply, conjTranspose_apply, Matrix.zero_apply, map_add,
    map_zero, star_def, conj_conj] at h4
  exact eq_neg_of_add_eq_zero_left h4
end GlobalTheory.HermFrame
