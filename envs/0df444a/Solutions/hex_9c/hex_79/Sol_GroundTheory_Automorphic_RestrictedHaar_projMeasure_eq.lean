-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.projMeasure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:44:42.25867+00:00
-- url     : https://prove2.me/submissions/2b677dc5-6eba-4626-844e-fd320c9adb00

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_77.hex_1f.Thm_GroundTheory_Automorphic_RestrictedHaar_mem_box
import Theorems.hex_a0.hex_f2.Thm_GroundTheory_Automorphic_RestrictedHaar_proj_apply
import Theorems.hex_20.hex_4e.Thm_GroundTheory_Automorphic_RestrictedHaar_projMeasure_apply
import Theorems.hex_a5.hex_0c.Thm_GroundTheory_Automorphic_RestrictedHaar_isHaarMeasure_projMeasure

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
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
variable [∀ i, LocallyCompactSpace (G i)]
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i))) (hCc : ∀ i, IsCompact (C i : Set (G i)))
    (μ : Measure (Πʳ i, [G i, (C i : Set (G i))])) [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i))
    [∀ i, (ν i).IsHaarMeasure] (hν : ∀ i, ν i (C i) = 1) (T : Finset ι) :
    projMeasure C μ T =
      μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} • Measure.pi (fun i : T ↦ ν i) := by
  have := isHaarMeasure_projMeasure C hCo hCc μ T
  have h := Measure.isMulLeftInvariant_eq_smul (projMeasure C μ T) (Measure.pi fun i : T ↦ ν i)
  set B : Set ((i : T) → G i) := Set.univ.pi fun i ↦ (C i : Set (G i)) with hBdef
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun i ↦ (hCo i).measurableSet
  have hpi : Measure.pi (fun i : T ↦ ν i) B = 1 := by
    rw [hBdef, Measure.pi_pi]
    simp [hν]
  have hproj : projMeasure C μ T B = μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} := by
    rw [projMeasure_apply C μ T hB]
    congr 1
    ext x
    simp only [hBdef, mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, true_implies, SetLike.mem_coe,
      mem_ofPred_eq, mem_box, proj_apply]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ T
      · exact h2 ⟨i, hi⟩
      · exact h1 i hi
    · intro h
      exact ⟨fun i _ ↦ h i, fun i ↦ h i⟩
  have hc : ((projMeasure C μ T).haarScalarFactor (Measure.pi fun i : T ↦ ν i) : ℝ≥0∞) =
      μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} := by
    have := congrArg (fun m : Measure ((i : T) → G i) ↦ m B) h
    simp only [Measure.smul_apply, hpi, ENNReal.smul_def, smul_eq_mul, mul_one] at this
    rw [← hproj, this]
  conv_lhs => rw [h]
  rw [← hc]
  rfl
end GroundTheory.Automorphic.RestrictedHaar
