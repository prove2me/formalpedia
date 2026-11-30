-- Prove2me | solution 1 for GroundTheory.Automorphic.Measures.parabolicChart_leftModulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:55:18.64659+00:00
-- url     : https://prove2.me/submissions/db24b464-7b4a-43f6-8a94-a685b0d5e272

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Theorems.hex_ad.hex_3e.Thm_GroundTheory_Automorphic_Measures_distribHaarChar_pi_eq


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
namespace GroundTheory.Automorphic.Measures
theorem _root_.solution (p : blockUpper F n β) :
    (parabolicChart F n β).leftModulus p =
      distribHaarChar F (LinearEquiv.det (mulLeftLie F n β p)) := by
  rw [LinearChart.leftModulus, distribHaarChar_pi_eq]
  congr 1
  exact LinearEquiv.det_conj (mulLeftLie F n β p) (parabolicCoord F n β)
end GroundTheory.Automorphic.Measures
