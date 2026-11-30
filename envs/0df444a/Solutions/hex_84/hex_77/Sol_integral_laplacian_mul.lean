-- Prove2me | solution 1 for integral_laplacian_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:12.229585+00:00
-- url     : https://prove2.me/submissions/e6c546af-8fec-4336-bc36-d5f0815697a0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_92.hex_c9.Thm_laplacian_eq_fderiv_fderiv
public import Theorems.hex_04.hex_3b.Thm_P2M_hasCompactSupport_clm_apply__9f7e94eb861e
public import Theorems.hex_f7.hex_2e.Thm_continuous_fderiv_fderiv_of_contDiff
public import Theorems.hex_a5.hex_69.Thm_integral_fderiv_fderiv_mul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {w ψ : ℂ → ℂ} (hw : ContDiff ℝ 2 w) (hψ : ContDiff ℝ 2 ψ)
    (hwc : HasCompactSupport w) :
    ∫ x, Laplacian.laplacian w x * ψ x = ∫ x, w x * Laplacian.laplacian ψ x := by
  have hc2 : ∀ {f : ℂ → ℂ}, ContDiff ℝ 2 f → ∀ v : ℂ,
      Continuous fun x => fderiv ℝ (fderiv ℝ f) x v v := fun hf v =>
    ((continuous_fderiv_fderiv_of_contDiff hf).clm_apply continuous_const).clm_apply
      continuous_const
  have hcs : ∀ v : ℂ, HasCompactSupport fun x => fderiv ℝ (fderiv ℝ w) x v v := fun v =>
    hasCompactSupport_clm_apply₂ ((hwc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)) v v
  simp_rw [laplacian_eq_fderiv_fderiv, add_mul, mul_add]
  rw [integral_add, integral_add, integral_fderiv_fderiv_mul hw hψ hwc 1,
    integral_fderiv_fderiv_mul hw hψ hwc I]
  · exact (hw.continuous.mul (hc2 hψ 1)).integrable_of_hasCompactSupport hwc.mul_right
  · exact (hw.continuous.mul (hc2 hψ I)).integrable_of_hasCompactSupport hwc.mul_right
  · exact ((hc2 hw 1).mul hψ.continuous).integrable_of_hasCompactSupport (hcs 1).mul_right
  · exact ((hc2 hw I).mul hψ.continuous).integrable_of_hasCompactSupport (hcs I).mul_right
