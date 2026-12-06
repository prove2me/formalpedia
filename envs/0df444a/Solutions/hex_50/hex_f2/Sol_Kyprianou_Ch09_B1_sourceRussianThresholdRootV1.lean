-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianThresholdRootV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:30:03.558824+00:00
-- url     : https://prove2.me/submissions/9cfcae03-1a09-4ea6-bf55-0ec65d219126

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- A continuous scale gap that starts positive and becomes nonpositive
attains its first zero at the source's strictly positive threshold. -/
theorem solution (q : ℝ) (W : ℝ → ℝ)
    (hcont : ContinuousOn (fun x => scaleZ q W x - q * W x) (Ici 0))
    (h0 : q * W 0 < 1)
    (hcross : ∃ u : ℝ, 0 ≤ u ∧ scaleZ q W u ≤ q * W u) :
    0 < russianThreshold q W ∧
      scaleZ q W (russianThreshold q W) = q * W (russianThreshold q W) := by
  let f : ℝ → ℝ := fun x => scaleZ q W x - q * W x
  let S : Set ℝ := {x : ℝ | x ∈ Ici 0 ∧ f x ≤ 0}
  let z := sInf S
  have hz : russianThreshold q W = z := by
    unfold russianThreshold
    congr 1
    ext u
    simp [S, f, sub_nonpos]
  have hpositive : 0 < f 0 := by simpa [f, scaleZ, sub_pos] using h0
  have hS : S.Nonempty := by
    obtain ⟨u, hu, he⟩ := hcross
    exact ⟨u, hu, sub_nonpos.mpr he⟩
  have hb : BddBelow S := ⟨0, fun _ hu => hu.1⟩
  have hc : IsClosed S := isClosed_Ici.isClosed_le hcont continuousOn_const
  have hmem : z ∈ S := hc.csInf_mem hS hb
  have hzn : 0 ≤ z := hmem.1
  have hfz : f z ≤ 0 := hmem.2
  have hzpos : 0 < z := by
    refine lt_of_le_of_ne hzn ?_
    intro h
    rw [← h] at hfz
    exact hpositive.not_ge hfz
  have hfeq : f z = 0 := by
    by_contra! hne
    have hlt : f z < 0 := lt_of_le_of_ne hfz hne
    have hcont' : ContinuousOn f (Icc 0 z) := hcont.mono (fun _ hu => hu.1)
    obtain ⟨u, hu, hf⟩ := intermediate_value_Icc' hzn hcont' ⟨hlt.le, hpositive.le⟩
    have hltz : u < z := by
      refine lt_of_le_of_ne hu.2 ?_
      rintro rfl
      exact hlt.ne hf
    have hum : u ∈ S := ⟨hu.1, hf.le⟩
    exact hltz.not_ge (csInf_le hb hum)
  rw [hz]
  exact ⟨hzpos, sub_eq_zero.mp hfeq⟩
