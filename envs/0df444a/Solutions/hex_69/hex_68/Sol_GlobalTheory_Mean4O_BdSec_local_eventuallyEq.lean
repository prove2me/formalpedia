-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.local_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:26.471427+00:00
-- url     : https://prove2.me/submissions/a4355976-9ef0-41af-929c-3123d07f4e67

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_56.hex_08.Thm_GlobalTheory_Mean4O_BdSec_local_eq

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
theorem _root_.solution (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (h0 : (A.chart j).symm y ∉ bdry s) :
    ∀ᶠ z in 𝓝 y, r ((A.chart j).symm z) = Real.exp 1 - 2 *
      (Real.log ‖s ((A.chart j).symm y) ((A.chart j).symm z)‖ - L.φ ((A.chart j).symm y) ((A.chart j).symm z)) := by
  have hm : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U ((A.chart j).symm y) := ⟨hy, L.mem_U _⟩
  filter_upwards [((A.chart j).isOpen_inter_preimage_symm (L.isOpen_U _)).mem_nhds hm,
    (hS.1 _ j y hm).continuousAt.eventually_ne h0] with z hz hz0
  exact local_eq hS hr hz.2 hz0
end GlobalTheory.Mean4O.BdSec
