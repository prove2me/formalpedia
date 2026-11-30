-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.local_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:43:30.726035+00:00
-- url     : https://prove2.me/submissions/c7b4a789-6c74-4132-85c3-5068a0f4f3b6

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_8f.hex_03.Thm_ReciprocityTheory_AnForm_M_logNormSecLocal
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
variable {r : X → ℝ}
namespace GlobalTheory.Mean4O.BdSec
theorem _root_.solution (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x) {x z : X} (hz : z ∈ L.U x)
    (h0 : s x z ≠ 0) : r z = Real.exp 1 - 2 * (Real.log ‖s x z‖ - L.φ x z) := by
  rw [hr z fun h => h0 ((bdry_iff hS hz).1 h), rW, logNormSecLocal A L s x z hS hz h0]
end GlobalTheory.Mean4O.BdSec
