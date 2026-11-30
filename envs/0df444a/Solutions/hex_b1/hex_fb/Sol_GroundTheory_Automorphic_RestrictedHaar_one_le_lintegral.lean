-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.one_le_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:40:52.617503+00:00
-- url     : https://prove2.me/submissions/6dce21d9-16e5-438b-bfd9-603201f5bf08

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct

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
theorem _root_.solution (ν : ∀ i, Measure (G i)) (hν : ∀ i, ν i (C i) = 1) (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (F : ∀ i, G i → ℂ) {i : ι} (h : ∀ c ∈ C i, F i c = 1) : 1 ≤ ∫⁻ y, ‖F i y‖ₑ ∂ν i := by
  calc (1 : ℝ≥0∞) = ∫⁻ y in (C i : Set (G i)), 1 ∂ν i := by rw [setLIntegral_const, one_mul, hν]
    _ = ∫⁻ y in (C i : Set (G i)), ‖F i y‖ₑ ∂ν i :=
        setLIntegral_congr_fun (hCo i).measurableSet fun y hy ↦ by rw [h y hy, enorm_one]
    _ ≤ _ := setLIntegral_le_lintegral _ _
end GroundTheory.Automorphic.RestrictedHaar
