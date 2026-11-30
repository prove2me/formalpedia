-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.ge_of_mm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:25:43.43431+00:00
-- url     : https://prove2.me/submissions/62a73f73-768a-4f42-b7c9-d08cd5ac1bdd

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MaximalIdealCongruence
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {V : VF C} {a : C} (h : V.MM a) : V.Ge 0 a := by
  unfold VF.MM at h
  unfold VF.Ge
  exact_mod_cast le_of_lt h
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
