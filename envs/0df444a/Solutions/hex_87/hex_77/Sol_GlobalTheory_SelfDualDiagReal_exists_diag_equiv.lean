-- Prove2me | solution 1 for GlobalTheory.SelfDualDiagReal.exists_diag_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:07:07.878682+00:00
-- url     : https://prove2.me/submissions/ef4dd183-35d5-4c89-be93-0ce6f9271e57

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_91.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmForm
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FourierTransform Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.SelfDualDiagReal
namespace GlobalTheory.SelfDualDiagReal
theorem _root_.solution (κ : Type) [Fintype κ] (d : κ → ℝ) (hd : ∀ k, d k ≠ 0) :
    ∃ D : (κ → ℝ) ≃L[ℝ] (κ → ℝ), (∀ y k, D y k = d k * y k) ∧
      ∀ g : (κ → ℝ) → ℂ, ∫ x, g (D x) = ((|∏ k, d k|⁻¹ : ℝ) : ℂ) * ∫ w, g w := by
  classical
  set f : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) := Matrix.toLin' (Matrix.diagonal d) with hf
  have hdet : LinearMap.det f = ∏ k, d k := by
    rw [hf, LinearMap.det_toLin', Matrix.det_diagonal]
  have hne : LinearMap.det f ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hd k
  set D : (κ → ℝ) ≃L[ℝ] (κ → ℝ) := (LinearMap.equivOfDetNeZero f hne).toContinuousLinearEquiv
    with hDdef
  have hDf : ∀ x, D x = f x := fun x => rfl
  refine ⟨D, ?_, ?_⟩
  · intro y k
    rw [hDf, hf, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  · intro g
    have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (κ → ℝ)) hne
    have hcoe : (⇑D.toHomeomorph : (κ → ℝ) → (κ → ℝ)) = ⇑f := rfl
    have h := D.toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure (κ → ℝ))) g
    rw [hcoe, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hdet,
      abs_inv] at h
    calc ∫ x, g (D x) = ∫ x, g (f x) := rfl
      _ = _ := by rw [← h, Complex.real_smul]
end GlobalTheory.SelfDualDiagReal
