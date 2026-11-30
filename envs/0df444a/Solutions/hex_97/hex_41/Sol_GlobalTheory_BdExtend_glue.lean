-- Prove2me | solution 1 for GlobalTheory.BdExtend.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:07:08.692143+00:00
-- url     : https://prove2.me/submissions/65699945-b345-4a1f-92e2-0860df41ce64

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
import Theorems.hex_67.hex_69.Thm_GlobalTheory_BdExtend_smoothOn_cont
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BdExtend
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.BdExtend
theorem _root_.solution {Z : Set X} (hZ : Dense Zᶜ) {u : X → ℝ}
    (h : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ g : X → ℝ, A.SmoothOn V g ∧ ∀ y ∈ V, y ∉ Z → g y = u y) :
    ∃ g : X → ℝ, A.Smooth g ∧ ∀ x, x ∉ Z → g x = u x := by
  choose V hVo hxV g hg hgu using h
  refine ⟨fun y => g y y, fun j z hz => ?_, fun x hx => hgu x x (hxV x) hx⟩
  have key : ∀ x, ∀ y ∈ V x, g y y = g x y := by
    intro x y hy
    have hO := (hVo x).inter (hVo y)
    have h1 : EqOn (g y) (g x) ((V x ∩ V y) ∩ Zᶜ) := fun p hp => by
      rw [hgu y p hp.1.2 hp.2, hgu x p hp.1.1 hp.2]
    exact h1.of_subset_closure ((smoothOn_cont (hVo y) (hg y)).mono inter_subset_right)
      ((smoothOn_cont (hVo x) (hg x)).mono inter_subset_left) inter_subset_left
      (hZ.open_subset_closure_inter hO) ⟨hy, hxV y⟩
  apply ContDiffAt.contDiffWithinAt
  have hN := ((A.chart j).isOpen_inter_preimage_symm (hVo ((A.chart j).symm z))).mem_nhds ⟨hz.1, hxV _⟩
  refine ((hg _ j).contDiffAt hN).congr_of_eventuallyEq ?_
  filter_upwards [hN] with p hp
  exact key _ _ hp.2
end GlobalTheory.BdExtend
