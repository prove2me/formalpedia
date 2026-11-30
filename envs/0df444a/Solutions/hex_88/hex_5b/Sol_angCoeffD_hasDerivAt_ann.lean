-- Prove2me | solution 1 for angCoeffD_hasDerivAt_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:41.546394+00:00
-- url     : https://prove2.me/submissions/29e69316-528a-4729-bc0b-b5eb65610e02

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_84.hex_46.Thm_continuous_polar
public import Theorems.hex_04.hex_02.Thm_hasDerivAt_intervalIntegral_param
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_9a.hex_90.Thm_hasDerivAt_ofReal_mul
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus
public import Theorems.hex_9b.hex_ff.Thm_ann_hasFDerivAt_fderiv
public import Theorems.hex_64.hex_97.Thm_ann_continuousOn_fderiv_fderiv
public import Theorems.hex_65.hex_e4.Thm_polar_mapsTo_ann
public import Theorems.hex_8f.hex_7e.Thm_continuous_fderiv_polar_comp_ann

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) {ρ : ℝ}
    (ha : 0 ≤ a) (hρ : ρ ∈ Ioo a b) : HasDerivAt (angCoeffD ψ n) (angCoeffD2 ψ n ρ) ρ := by
  set δ := min (ρ - a) (b - ρ) / 2 with hδ
  have hδ0 : 0 < δ := by have := lt_min (sub_pos.2 hρ.1) (sub_pos.2 hρ.2); positivity
  have h0 : a < ρ - δ := by have := min_le_left (ρ - a) (b - ρ); linarith
  have h1 : ρ + δ < b := by have := min_le_right (ρ - a) (b - ρ); linarith
  have habs : ∀ ρ' ∈ Ioo (ρ - δ) (ρ + δ), |ρ'| ∈ Ioo a b := fun ρ' h' => by
    rw [abs_of_pos (by linarith [h'.1])]; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  refine HasDerivAt.const_mul _ (hasDerivAt_intervalIntegral_param
    (G := fun ρ θ => cexp (-(n * θ * I)) * fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I)))
    (G' := fun ρ θ => cexp (-(n * θ * I)) *
      fderiv ℝ (fderiv ℝ ψ) (ρ * cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I))) hδ0
    (fun ρ' h' => (by fun_prop : Continuous fun θ : ℝ => cexp (-(n * θ * I))).mul
      ((continuous_fderiv_polar_comp_ann hψ (habs ρ' h')).clm_apply (by fun_prop))) ?_ ?_)
  · refine ContinuousOn.mul (by fun_prop) ?_
    exact (((ann_continuousOn_fderiv_fderiv hψ).comp continuous_polar.continuousOn
      (polar_mapsTo_ann ha h0 h1)).clm_apply (by fun_prop)).clm_apply (by fun_prop)
  · intro ρ' h' θ
    have hz := polar_mem_annulus θ (habs ρ' h')
    have h1 : HasDerivAt (fun ρ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)))
        (fderiv ℝ (fderiv ℝ ψ) (ρ' * cexp (θ * I)) (cexp (θ * I))) ρ' :=
      ((ann_hasFDerivAt_fderiv hψ) hz).comp_hasDerivAt ρ' (hasDerivAt_ofReal_mul (cexp (θ * I)) ρ')
    have h2 := h1.clm_apply (hasDerivAt_const ρ' (cexp (θ * I)))
    rw [ContinuousLinearMap.map_zero, add_zero] at h2
    exact h2.const_mul _
