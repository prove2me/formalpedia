-- Prove2me | solution 1 for Besicovitch.exists_compact_uniformDensitySet_measure_sdiff_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:14.560743+00:00
-- url     : https://prove2.me/submissions/80550166-9bd9-49ae-9b6b-ca0baf3b37f9

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
public import Theorems.hex_2b.hex_8d.Thm_Besicovitch_exists_uniformDensitySet_measure_sdiff_lt
public import Theorems.hex_05.hex_d6.Thm_Besicovitch_measurableSet_uniformDensitySet


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]
variable [CompleteSpace X]
namespace Besicovitch
theorem _root_.solution {A : Set X}
    (hA : MeasurableSet A) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal gamma < lowerOneDensity A x)
    (hfinite : μH[1] A ≠ ∞) {epsilon : ℝ≥0∞} (hepsilon : 0 < epsilon) :
    ∃ (m : ℕ) (F : Set X), IsCompact F ∧
      F ⊆ uniformDensitySet (μH[1].restrict A) A gamma m ∧ μH[1] (A \ F) < epsilon := by
  letI : IsFiniteMeasure (μH[1].restrict A) := isFiniteMeasure_restrict.mpr hfinite
  have hhalf : 0 < epsilon / 2 := ENNReal.div_pos hepsilon.ne' (by norm_num)
  obtain ⟨m, hm⟩ :=
    exists_uniformDensitySet_measure_sdiff_lt hA hgamma hdensity hfinite hhalf
  let G := uniformDensitySet (μH[1].restrict A) A gamma m
  have hG : MeasurableSet G := measurableSet_uniformDensitySet _ hA _ _
  have hG_finite : μH[1] G ≠ ∞ :=
    ne_top_of_le_ne_top hfinite <| measure_mono fun _ hx ↦ hx.1
  obtain ⟨F, hFG, hF_compact, hGF⟩ :=
    hG.exists_isCompact_sdiff_lt hG_finite hhalf.ne'
  refine ⟨m, F, hF_compact, hFG, ?_⟩
  have hsubset : A \ F ⊆ (A \ G) ∪ (G \ F) := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inr ⟨hxG, hx.2⟩
    · exact Or.inl ⟨hx.1, hxG⟩
  calc
    μH[1] (A \ F) ≤ μH[1] ((A \ G) ∪ (G \ F)) := measure_mono hsubset
    _ ≤ μH[1] (A \ G) + μH[1] (G \ F) := MeasureTheory.measure_union_le _ _
    _ < epsilon / 2 + epsilon / 2 := ENNReal.add_lt_add hm hGF
    _ = epsilon := ENNReal.add_halves epsilon
end Besicovitch
