-- Prove2me | solution 1 for HsVirial.testSectionRadius_sq_eq_piecewise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:16.097186+00:00
-- url     : https://prove2.me/submissions/1e517d07-e889-49f9-81a1-6bd9cc54603c

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_34.hex_80.Thm_HsVirial_testSectionRadius_sq_eq_right
import Theorems.hex_da.hex_d1.Thm_HsVirial_testSectionRadius_sq_eq_left
import Theorems.hex_0b.hex_67.Thm_HsVirial_testSectionRadius_sq_eq_zero_of_le
import Theorems.hex_b4.hex_c7.Thm_HsVirial_testSectionRadius_sq_eq_zero_of_gt
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    testSectionRadius s t ^ 2 =
      (Ioc (s - 1) (s / 2)).indicator (fun u : ℝ => 1 - (u - s) ^ 2) t +
      (Ioc (s / 2) 1).indicator (fun u : ℝ => 1 - u ^ 2) t := by
  by_cases hleft : t ∈ Ioc (s - 1) (s / 2)
  · rw [Set.indicator_of_mem hleft]
    have hright : t ∉ Ioc (s / 2) 1 := by
      intro hright
      exact (not_lt_of_ge hleft.2) hright.1
    rw [Set.indicator_of_notMem hright, add_zero]
    exact testSectionRadius_sq_eq_right s t hs0 hs1 hleft.1 hleft.2
  · by_cases hright : t ∈ Ioc (s / 2) 1
    · rw [Set.indicator_of_notMem hleft, zero_add,
        Set.indicator_of_mem hright]
      exact testSectionRadius_sq_eq_left s t hs0 hs1 hright.1 hright.2
    · have hleft' : ¬(s - 1 < t ∧ t ≤ s / 2) := by
        simpa only [mem_Ioc] using hleft
      have hright' : ¬(s / 2 < t ∧ t ≤ 1) := by
        simpa only [mem_Ioc] using hright
      by_cases hlow : t ≤ s - 1
      · rw [Set.indicator_of_notMem hleft,
          Set.indicator_of_notMem hright, add_zero]
        exact testSectionRadius_sq_eq_zero_of_le s t hlow
      · have hmid : s / 2 < t := by
          by_contra hmid
          apply hleft'
          exact ⟨by linarith, le_of_not_gt hmid⟩
        have htop : 1 < t := by
          by_contra htop
          apply hright'
          exact ⟨hmid, le_of_not_gt htop⟩
        rw [Set.indicator_of_notMem hleft,
          Set.indicator_of_notMem hright, add_zero]
        exact testSectionRadius_sq_eq_zero_of_gt s t htop
end HsVirial
