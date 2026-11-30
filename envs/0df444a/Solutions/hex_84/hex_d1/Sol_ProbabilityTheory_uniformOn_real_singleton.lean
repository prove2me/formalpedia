-- Prove2me | solution 1 for ProbabilityTheory.uniformOn_real_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:46:08.245143+00:00
-- url     : https://prove2.me/submissions/3d72d246-e334-4d54-9449-14b4dbb8f2aa

module
public import Mathlib.Probability.UniformOn
public import Definitions.hex_96.hex_8a.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Data_Set_Basic
public import Definitions.hex_8a.hex_16.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Data_Set_Card
public import Definitions.hex_a7.hex_3d.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_UniformOn
public import Theorems.hex_f4.hex_46.Thm_ProbabilityTheory_uniformOn_real
public import Theorems.hex_a4.hex_22.Thm_Set_ncard_inter_singleton


set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory Measure
open ProbabilityTheory
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ω'] [MeasurableSingletonClass Ω'] {s t : Set Ω} {x : Ω}
namespace ProbabilityTheory
theorem _root_.solution (hs : s.Finite) (ω : Ω) [Decidable (ω ∈ s)] :
    (uniformOn s).real {ω} = if ω ∈ s then (s.ncard : ℝ)⁻¹ else 0 := by
  simp [uniformOn_real hs, Set.ncard_inter_singleton]; split <;> simp
end ProbabilityTheory
