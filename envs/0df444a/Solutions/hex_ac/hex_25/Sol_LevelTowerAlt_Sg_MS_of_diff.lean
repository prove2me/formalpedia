-- Prove2me | solution 1 for LevelTowerAlt.Sg.MS.of_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:47.959365+00:00
-- url     : https://prove2.me/submissions/ac72a215-48d5-432c-849e-3ff6fc1dc59f

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
namespace LevelTowerAlt.Sg
namespace MS
theorem _root_.solution (hU : IsOpen U) {A : (Fin n → ℂ) → Matrix l m ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) U) : MS ℂ U A :=
  fun i j => (ReciprocityTheory.AnForm.Osgood.osgood n U _ hU (h i j)).contDiffOn_of_completeSpace
end MS
end LevelTowerAlt.Sg
