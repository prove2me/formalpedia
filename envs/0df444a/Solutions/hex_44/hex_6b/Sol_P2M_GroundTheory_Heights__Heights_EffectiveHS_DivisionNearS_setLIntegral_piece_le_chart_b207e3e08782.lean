-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_setLIntegral_piece_le_chart_b207e3e08782
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:15.659308+00:00
-- url     : https://prove2.me/submissions/14e6f272-a3c2-4729-9208-b3719a750627

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Theorems.hex_4f.hex_12.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtNonInt_det_restrictScalars_complex_a6b05f615435
import Theorems.hex_db.hex_70.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurableSet_piece_0b28c8e4eadc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution {U : Type} [TopologicalSpace U] (A : FinHolAtlas D U)
    (f : Fin A.n → U → ℝ≥0∞) (c : Fin A.n) (W : Set U) (hW : IsOpen W)
    (hWc : W ⊆ (A.chart c).source)
    (hf : ∀ j, ∀ p ∈ (A.chart j).source ∩ W,
      f j p = ENNReal.ofReal (‖jac A j c p‖ ^ 2) * f c p) (j : Fin A.n) :
    ∫⁻ y in piece A j ∩ ((A.chart j).target ∩ (A.chart j).symm ⁻¹' W), f j ((A.chart j).symm y) ≤
      ∫⁻ z in A.chart c '' W, f c ((A.chart c).symm z) := by
  set G : (Fin D → ℂ) → ℝ≥0∞ := fun z => f c ((A.chart c).symm z)
  set B := piece A j ∩ ((A.chart j).target ∩ (A.chart j).symm ⁻¹' W) with hBdef
  let φ : (Fin D → ℂ) → (Fin D → ℂ) := A.chart c ∘ (A.chart j).symm
  have hBmeas : MeasurableSet B := (ExtensionProof.measurableSet_piece A j).inter
    ((A.chart j).continuousOn_symm.isOpen_inter_preimage (A.chart j).open_target hW).measurableSet
  have hBmem : ∀ y ∈ B, y ∈ (A.chart j).target ∧ (A.chart j).symm y ∈ W := fun y hy =>
    ⟨hy.2.1, hy.2.2⟩
  have hderiv : ∀ y ∈ B, HasFDerivWithinAt φ ((fderiv ℂ φ y).restrictScalars ℝ) B y := by
    intro y hy
    obtain ⟨hyt, hyW⟩ := hBmem y hy
    have han : AnalyticAt ℂ φ y := A.holo j c y ⟨hyt, hWc hyW⟩
    exact (han.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn φ B := by
    intro y₁ h₁ y₂ h₂ h
    obtain ⟨h₁t, h₁W⟩ := hBmem y₁ h₁
    obtain ⟨h₂t, h₂W⟩ := hBmem y₂ h₂
    have := (A.chart c).injOn (hWc h₁W) (hWc h₂W) h
    rw [← (A.chart j).right_inv h₁t, ← (A.chart j).right_inv h₂t, this]
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBmeas hderiv hinj G
  have heq : ∫⁻ y in B, ENNReal.ofReal |((fderiv ℂ φ y).restrictScalars ℝ).det| * G (φ y)
      = ∫⁻ y in B, f j ((A.chart j).symm y) := by
    refine setLIntegral_congr_fun hBmeas fun y hy => ?_
    obtain ⟨hyt, hyW⟩ := hBmem y hy
    have hys : (A.chart j).symm y ∈ (A.chart j).source := (A.chart j).map_target hyt
    rw [hf j _ ⟨hys, hyW⟩, ExtNonInt.det_restrictScalars_complex, abs_of_nonneg (by positivity)]
    simp only [G, φ, Function.comp_apply, (A.chart c).left_inv (hWc hyW), jac,
      (A.chart j).right_inv hyt]
  have hsub : φ '' B ⊆ A.chart c '' W := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(A.chart j).symm y, (hBmem y hy).2, rfl⟩
  calc ∫⁻ y in B, f j ((A.chart j).symm y) = ∫⁻ z in φ '' B, G z := by rw [hcv, heq]
    _ ≤ ∫⁻ z in A.chart c '' W, G z := lintegral_mono_set hsub
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
