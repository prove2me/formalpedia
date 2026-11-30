-- Prove2me | solution 1 for LevelTowerAlt.Sg.MS.ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:19:08.725096+00:00
-- url     : https://prove2.me/submissions/eb613c24-ad52-4558-8b40-e569b1167000

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent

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
theorem _root_.solution {A : (Fin n → ℂ) → Matrix l m ℂ} (h : MS ℝ U A) : MS ℝ U (fun t => (A t)ᴴ) :=
  fun i j => Complex.conjCLE.contDiff.comp_contDiffOn (h j i)
end MS
end LevelTowerAlt.Sg
