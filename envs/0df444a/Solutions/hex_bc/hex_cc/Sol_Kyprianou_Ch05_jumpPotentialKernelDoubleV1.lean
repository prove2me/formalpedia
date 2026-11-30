-- Prove2me | solution 1 for Kyprianou.Ch05.jumpPotentialKernelDoubleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:07:32.035274+00:00
-- url     : https://prove2.me/submissions/7e7a7f63-b315-4719-aee7-99e6c5ae92d6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- With all positive overshoots and feasible undershoots allowed, the jump kernel is precisely the double integral over pre-jump heights and jump sizes whose crossing interval contains the level. -/
theorem solution
    (U Pi : Measure ℝ) (x : ℝ) (hx : 0 < x) :
    jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) =
      ∫⁻ v, ∫⁻ z, (if 0 ≤ v ∧ v ≤ x ∧ x < v+z then (1 : ENNReal) else 0) ∂Pi ∂U := by
  classical
  unfold jumpPotentialKernel
  have hinner (v : ℝ) (hv : v ∈ Icc 0 x) :
      (∫⁻ z in Ioi (x-v), (if z-(x-v) ∈ Ioi 0 ∧ x-v ∈ Icc 0 x
        then (1 : ENNReal) else 0) ∂Pi) = Pi (Ioi (x-v)) := by
    calc
      _ = ∫⁻ _ : ℝ in Ioi (x-v), (1 : ENNReal) ∂Pi := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
        have h1 : 0 < z-(x-v) := sub_pos.mpr hz
        have h2 : x-v ∈ Icc 0 x := ⟨sub_nonneg.mpr hv.2,sub_le_self x hv.1⟩
        simp [h1,h2]
      _ = _ := by simp
  have houter : (∫⁻ v in Icc 0 x, ∫⁻ z in Ioi (x-v),
      (if z-(x-v) ∈ Ioi 0 ∧ x-v ∈ Icc 0 x then (1 : ENNReal) else 0) ∂Pi ∂U)
      = ∫⁻ v in Icc 0 x, Pi (Ioi (x-v)) ∂U := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := U) measurableSet_Icc] with v hv
    exact hinner v hv
  calc
    _ = ∫⁻ v in Icc 0 x, Pi (Ioi (x-v)) ∂U := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := U) measurableSet_Icc] with v hv
      refine (show _ = (∫⁻ z in Ioi (x-v), (if z-(x-v) ∈ Ioi 0 ∧ x-v ∈ Icc 0 x then (1 : ENNReal) else 0) ∂Pi) from ?_).trans (hinner v hv)
      apply lintegral_congr
      intro z
      split_ifs <;> rfl
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ Icc 0 x
      · rw [Set.indicator_of_mem hv]
        have he : {z : ℝ | 0 ≤ v ∧ v ≤ x ∧ x < v+z} = Ioi (x-v) := by
          ext z
          change (0 ≤ v ∧ v ≤ x ∧ x < v+z) ↔ x-v < z
          constructor
          · intro h
            linarith [h.2.2]
          · intro h
            exact ⟨hv.1,hv.2,by linarith⟩
        have hi : (fun z : ℝ => if 0 ≤ v ∧ v ≤ x ∧ x < v+z then (1 : ENNReal) else 0) =
            (Ioi (x-v)).indicator (fun _ => (1 : ENNReal)) := by
          funext z
          rw [Set.indicator_apply]
          have h := Set.ext_iff.mp he z
          change (0 ≤ v ∧ v ≤ x ∧ x < v+z) ↔ z ∈ Ioi (x-v) at h
          by_cases hz : z ∈ Ioi (x-v)
          · rw [if_pos hz,if_pos (h.mpr hz)]
          · rw [if_neg hz,if_neg (fun hz' => hz (h.mp hz'))]
        rw [hi,lintegral_indicator measurableSet_Ioi]
        simp
      · rw [Set.indicator_of_notMem hv]
        symm
        apply lintegral_eq_zero_of_ae_eq_zero
        exact Filter.Eventually.of_forall (fun z => if_neg (fun h => hv ⟨h.1,h.2.1⟩))
