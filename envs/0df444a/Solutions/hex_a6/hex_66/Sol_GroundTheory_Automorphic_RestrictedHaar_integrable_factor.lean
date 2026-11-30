-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.integrable_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:19.981113+00:00
-- url     : https://prove2.me/submissions/b298dd71-5611-483d-a028-37ea9dc0a1f4

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_e9.hex_72.Thm_GroundTheory_Automorphic_RestrictedHaar_measure_setOf_forall_mem_pos
import Theorems.hex_4f.hex_81.Thm_GroundTheory_Automorphic_RestrictedHaar_exists_finset_of_eventually
import Theorems.hex_37.hex_c1.Thm_GroundTheory_Automorphic_RestrictedHaar_mul_prod_lintegral_le
import Theorems.hex_b1.hex_fb.Thm_GroundTheory_Automorphic_RestrictedHaar_one_le_lintegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure] (hν : ∀ i, ν i (C i) = 1)
    (F : ∀ i, G i → ℂ) (hF : ∀ i, Measurable (F i)) (hF1 : ∀ᶠ i in cofinite, ∀ c ∈ C i, F i c = 1)
    (Φ : Πʳ i, [G i, (C i : Set (G i))] → ℂ) (hΦ : ∀ x, Φ x = ∏ᶠ i, F i (x i)) (hint : Integrable Φ μ)
    (hne : ∀ i, (¬ ∀ c ∈ C i, F i c = 1) → ∫⁻ y, ‖F i y‖ₑ ∂ν i ≠ 0) (i : ι) :
    Integrable (F i) (ν i) := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_finset_of_eventually C hF1
  set T := insert i T₀
  have hT : ∀ j ∉ T, ∀ c ∈ C j, F j c = 1 := fun j hj ↦ hT₀ j fun h ↦ hj (Finset.mem_insert_of_mem h)
  have hpos : ∀ j, ∫⁻ y, ‖F j y‖ₑ ∂ν j ≠ 0 := by
    intro j
    by_cases h : ∀ c ∈ C j, F j c = 1
    · exact (lt_of_lt_of_le one_pos (one_le_lintegral C ν hν hCo F h)).ne'
    · exact hne j h
  have hle := mul_prod_lintegral_le C hCo hCc μ ν hν F hF hT Φ hΦ
  have hfin : μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} *
      ∏ j ∈ T, ∫⁻ y, ‖F j y‖ₑ ∂ν j ≠ ⊤ := (lt_of_le_of_lt hle hint.2).ne
  have hprod : ∏ j ∈ T, ∫⁻ y, ‖F j y‖ₑ ∂ν j ≠ ⊤ :=
    (ENNReal.lt_top_of_mul_ne_top_right hfin (measure_setOf_forall_mem_pos C hCo μ).ne').ne
  rw [← Finset.mul_prod_erase T _ (Finset.mem_insert_self i T₀)] at hprod
  have hi : ∫⁻ y, ‖F i y‖ₑ ∂ν i < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_left hprod (Finset.prod_ne_zero_iff.2 fun j _ ↦ hpos j)
  exact ⟨(hF i).aestronglyMeasurable, hi⟩
end GroundTheory.Automorphic.RestrictedHaar
