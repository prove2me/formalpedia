-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.measure_fundamentalDomain_rationalGLOne_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:32:52.692724+00:00
-- url     : https://prove2.me/submissions/748a0ad4-4b39-4b55-b078-6ace8880151d

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_42.hex_f0.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_pos_lt_top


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
theorem _root_.solution :
    μ (fundamentalDomain (rationalGLOne K n)) < ⊤ := by
  have := isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  exact (measure_fundamentalDomain_pos_lt_top (rationalGLOne K n) μ).2
end GroundTheory.Automorphic.GJGlobal
