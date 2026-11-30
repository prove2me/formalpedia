-- Prove2me | solution 1 for GroundTheory.Automorphic.Measures.haarParabolic_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:59:39.458356+00:00
-- url     : https://prove2.me/submissions/a29aa0f2-be6a-43f5-bec8-724487e99edb

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Theorems.hex_ba.hex_37.Thm_GroundTheory_Automorphic_Measures_parabolicChart_leftModulus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
variable (μ₀ : Measure (ParabolicIndex n β → F)) [μ₀.IsAddHaarMeasure]
namespace GroundTheory.Automorphic.Measures
theorem _root_.solution :
    haarParabolic μ₀ = (μ₀.comap fun (p : blockUpper F n β) (s : ParabolicIndex n β) =>
      ((p : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) s.1.1 s.1.2).withDensity
        fun p => (((distribHaarChar F (LinearEquiv.det (mulLeftLie F n β p)))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [haarParabolic, LinearChart.haar]
  congr 1
  funext p
  rw [parabolicChart_leftModulus]
end GroundTheory.Automorphic.Measures
