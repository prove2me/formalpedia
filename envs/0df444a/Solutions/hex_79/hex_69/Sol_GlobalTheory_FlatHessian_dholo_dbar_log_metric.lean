-- Prove2me | solution 1 for GlobalTheory.FlatHessian.dholo_dbar_log_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:47:42.958057+00:00
-- url     : https://prove2.me/submissions/28de9748-ab0f-4df8-95c7-9e1007ac3935

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_da.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemannStatement
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVerticalStatement
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
import Definitions.hex_87.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
import Theorems.hex_97.hex_83.Thm_GlobalTheory_FlatHessian_riem_flatOf_I
import Theorems.hex_b4.hex_5a.Thm_GlobalTheory_FlatHessian_riem_flatOf_real
import Theorems.hex_2b.hex_38.Thm_P2M_GlobalTheory_FlatHessian_inv_map_ofReal__ae0f8a5813ee
import Theorems.hex_c0.hex_7e.Thm_GlobalTheory_T_curvature_form_vertical_riemann
import Theorems.hex_40.hex_75.Thm_GlobalTheory_T_ddc_log_vertical
import Theorems.hex_2d.hex_76.Thm_GlobalTheory_T_potential_mixed_derivative
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatHessian
namespace GlobalTheory.FlatHessian
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ} (hτ : IsPeriodMap B τ)
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P) (hc : ChernIsFlat B τ h)
    {b : E} (hb : b ∈ B) (z : Fin g → ℂ) (a c : Fin g),
    d10 (fun z' => d01 (fun z'' => (Real.log (h (b, z'')) : ℂ)) z' (ev c)) z (ev a) =
      -(π : ℂ) * (imPart τ b)⁻¹ a c := by
  intro E _ _ g B τ h hτ hh hpos hc b hb z a c
  have hB : IsOpen B := hτ.1
  set ψ : (Fin g → ℂ) → ℝ := fun z'' => Real.log (h (b, z'')) with hψdef
  have hh' : ContDiff ℝ ∞ (fun z'' : Fin g → ℂ => h (b, z'')) :=
    hh.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z'' => ⟨hb, trivial⟩)
  have hψ : ContDiff ℝ 2 ψ :=
    (hh'.log fun z'' => (hpos (b, z'') ⟨hb, trivial⟩).ne').of_le (WithTop.coe_le_coe.2 le_top)
  set Ω : (Fin g → ℂ) → (Fin g → ℂ) → ℝ := fun v w => riem (flatOf (τ b) v) (flatOf (τ b) w)
    with hΩdef
  have hΩ : ∀ v w, fderiv ℝ (fun z' => fderiv ℝ ψ z' (Complex.I • w)) z v -
      fderiv ℝ (fun z' => fderiv ℝ ψ z' (Complex.I • v)) z w = 4 * π * Ω v w := by
    intro v w
    have e := hc (b, z) ⟨hb, trivial⟩ (0, v) (0, w)
    rw [GlobalTheory.T.ddc_log_vertical hB hh hpos hb z v w, GlobalTheory.T.curvature_form_vertical_riemann hτ hb z v w] at e
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    rw [hΩdef]
    simp only
    rw [← e]
    field_simp
    ring
  have key := GlobalTheory.T.potential_mixed_derivative ψ hψ Ω z hΩ a c
  rw [hΩdef] at key
  simp only [riem_flatOf_I, riem_flatOf_real] at key
  rw [key]
  obtain ⟨_, hpd⟩ := hτ.2.2 b hb
  have hsym : ((τ b).map Complex.im)⁻¹ c a = ((τ b).map Complex.im)⁻¹ a c := by
    have := hpd.isHermitian.inv.apply a c
    simpa using this
  have hm : imPart τ b = ((τ b).map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
    simp [imPart, Matrix.map_map]; rfl
  rw [hm, inv_map_ofReal', Matrix.map_apply, hsym]
  simp
end GlobalTheory.FlatHessian
