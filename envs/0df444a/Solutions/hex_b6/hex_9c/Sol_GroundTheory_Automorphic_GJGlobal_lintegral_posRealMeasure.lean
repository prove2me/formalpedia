-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.lintegral_posRealMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:17.052381+00:00
-- url     : https://prove2.me/submissions/4c89d276-09dd-455c-bca7-03deb4d2a34e

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂posRealMeasure = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * f t := by
  rw [posRealMeasure]
  have h := lintegral_subtype_comap (μ := volume.withDensity fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
    (s := Ioi (0 : ℝ)) measurableSet_Ioi f
  refine h.trans ?_
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal t⁻¹ := ENNReal.measurable_ofReal.comp measurable_inv
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hm f measurableSet_Ioi
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl
end GroundTheory.Automorphic.GJGlobal
