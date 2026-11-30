-- Prove2me | solution 1 for GlobalTheory.T.hasStrictlySemistableChartAt_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:13.017456+00:00
-- url     : https://prove2.me/submissions/f08525c8-4b51-4568-8e34-5e4b0ab9cc47

import Mathlib
import Definitions.hex_c4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmooth
import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsStrictlySemistableIff
import Definitions.hex_50.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmoothStatement
import Theorems.hex_6c.hex_5b.Thm_GlobalTheory_SSG_chartAt_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (ϖ : O) (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of O)) (V : X.Opens) (x : X), x ∈ V → Smooth (V.ι ≫ p) → GlobalTheory.SSG.ChartAt ϖ p x := by
  first | (exact @GlobalTheory.SSG.chartAt_of_smooth) | (exact GlobalTheory.SSG.chartAt_of_smooth) | (intros; apply GlobalTheory.SSG.chartAt_of_smooth  <;> assumption)
end _root_.GlobalTheory.T
