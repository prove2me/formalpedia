-- Prove2me | solution 1 for GlobalTheory.VertChart.vert_chart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:41:04.524636+00:00
-- url     : https://prove2.me/submissions/3dedd536-c34d-4f2c-9781-30bd90f1fd52

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
import Theorems.hex_b5.hex_3b.Thm_GlobalTheory_VertChart_up_inv
import Theorems.hex_00.hex_70.Thm_GlobalTheory_VertChart_mdel_zero_vec
import Theorems.hex_96.hex_a3.Thm_GlobalTheory_VertChart_diagVal_vertForm
import Theorems.hex_fc.hex_28.Thm_GlobalTheory_VertChart_e_isUnit
import Theorems.hex_0d.hex_dd.Thm_GlobalTheory_VertChart_T_up
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_VertChart_theta_decomp
import Theorems.hex_29.hex_15.Thm_GlobalTheory_VertChart_mdel_T_up
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
namespace GlobalTheory.VertChart
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ)
    (U : Set (ι → ℂ)) (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y,
      ∀ lam : Fin n → ℝ, IsFlagChartAt π A y →
      ((∀ ξ, ξ ≠ 0 → fderiv ℂ π y ξ = 0 → 0 < diagVal (vertForm H π e lam y) ξ) ↔
        StrictAnti lam) := by
  intro E _ _ _ _ _ ι _ n U H Y π A e _ hF hE y hy lam hC
  set T := (A y)⁻¹ * e y with hTdef
  have hTu : IsUnit T.det := by
    rw [det_mul]; exact (isUnit_nonsing_inv_det _ (hF.isUnit y hy)).mul (e_isUnit hE hy)
  have hTup : Up T := T_up hF hE hy
  have hTi : Up T⁻¹ := up_inv hTup hTu
  have hD : ∀ ξ, fderiv ℂ π y ξ = 0 →
      Up (thetaOneZero H π e y ξ - T⁻¹ * flagDeriv A y ξ * T) := by
    intro ξ hv
    rw [theta_decomp hF hE hy hv, add_sub_cancel_right]
    exact hTi.mul (mdel_T_up hF hE hy ξ)
  constructor
  · intro hP b a hba
    obtain ⟨ξ, hv, hξ⟩ := hC.2 0 (T * Matrix.single a b 1 * T⁻¹)
    have hFX : Up (flagDeriv A y ξ - T * Matrix.single a b 1 * T⁻¹) := by
      intro l i hil; rw [Matrix.sub_apply, hξ i l hil, sub_self]
    have hconj : T⁻¹ * (T * Matrix.single a b 1 * T⁻¹) * T = Matrix.single a b 1 := by
      simp only [Matrix.mul_assoc, nonsing_inv_mul _ hTu, Matrix.mul_one,
        nonsing_inv_mul_cancel_left _ _ hTu]
    have hup : Up (thetaOneZero H π e y ξ - Matrix.single a b 1) := by
      have h2 : Up (T⁻¹ * (flagDeriv A y ξ - T * Matrix.single a b 1 * T⁻¹) * T) :=
        (hTi.mul hFX).mul hTup
      rw [Matrix.mul_sub, Matrix.sub_mul, hconj] at h2
      have := (hD ξ hv).add h2
      rwa [sub_add_sub_cancel] at this
    have hθ : ∀ l i, i < l → thetaOneZero H π e y ξ l i = Matrix.single a b (1 : ℂ) l i := by
      intro l i hil
      have := hup hil
      rwa [Matrix.sub_apply, sub_eq_zero] at this
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      have := hθ a b hba
      simp [thetaOneZero, mdel_zero_vec, conn] at this
    have h := hP ξ hξ0 hv
    rw [diagVal_vertForm] at h
    have hS : (∑ i, ∑ l ∈ Finset.Ioi i, (lam i - lam l) *
        normSq (thetaOneZero H π e y ξ l i)) = lam b - lam a := by
      rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
      · rw [hθ a b hba]; simp
      · intro l hl hla; rw [hθ l b (Finset.mem_Ioi.1 hl)]; simp [Matrix.single_apply, Ne.symm hla]
      · intro h; exact absurd (Finset.mem_Ioi.2 hba) h
      · intro i _ hib
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [hθ l i (Finset.mem_Ioi.1 hl)]; simp [Matrix.single_apply, Ne.symm hib]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hS] at h
    have hpi : 0 < 2 * Real.pi := by positivity
    have := (div_pos_iff_of_pos_right hpi).1 h
    linarith
  · intro hS ξ hξ0 hv
    rw [diagVal_vertForm]
    refine div_pos ?_ (by positivity)
    have hex : ∃ b a, b < a ∧ thetaOneZero H π e y ξ a b ≠ 0 := by
      by_contra hne
      push Not at hne
      have hθup : Up (thetaOneZero H π e y ξ) := fun a b hab => hne b a hab
      have hM : Up (T⁻¹ * flagDeriv A y ξ * T) := by
        have := hθup.sub (hD ξ hv); rwa [sub_sub_cancel] at this
      have hFup : Up (flagDeriv A y ξ) := by
        have := (hTup.mul hM).mul hTi
        rwa [show T * (T⁻¹ * flagDeriv A y ξ * T) * T⁻¹ = flagDeriv A y ξ by
          simp only [Matrix.mul_assoc, mul_nonsing_inv _ hTu, Matrix.mul_one,
            mul_nonsing_inv_cancel_left _ _ hTu]] at this
      exact hξ0 (hC.1 ξ hv fun i l hil => hFup hil)
    obtain ⟨b, a, hba, hne⟩ := hex
    apply Finset.sum_pos'
    · intro i _; apply Finset.sum_nonneg; intro l hl
      exact mul_nonneg (sub_nonneg.2 (hS (Finset.mem_Ioi.1 hl)).le) (normSq_nonneg _)
    · refine ⟨b, Finset.mem_univ _, Finset.sum_pos' ?_ ⟨a, Finset.mem_Ioi.2 hba, ?_⟩⟩
      · intro l hl; exact mul_nonneg (sub_nonneg.2 (hS (Finset.mem_Ioi.1 hl)).le) (normSq_nonneg _)
      · exact mul_pos (sub_pos.2 (hS hba)) (normSq_pos.2 hne)
end GlobalTheory.VertChart
