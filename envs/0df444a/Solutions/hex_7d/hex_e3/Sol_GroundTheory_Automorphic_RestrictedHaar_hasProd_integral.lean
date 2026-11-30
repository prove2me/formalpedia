-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.hasProd_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:18.989061+00:00
-- url     : https://prove2.me/submissions/0a5ba043-88d9-431f-b9ee-661c4d6059cd

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_e7.hex_6c.Thm_GroundTheory_Automorphic_RestrictedHaar_box_mono
import Theorems.hex_d2.hex_48.Thm_GroundTheory_Automorphic_RestrictedHaar_exists_mem_box
import Theorems.hex_84.hex_93.Thm_GroundTheory_Automorphic_RestrictedHaar_isOpen_box
import Theorems.hex_fe.hex_ba.Thm_GroundTheory_Automorphic_RestrictedHaar_measureReal_setOf_forall_mem_pos
import Theorems.hex_dd.hex_41.Thm_GroundTheory_Automorphic_RestrictedHaar_setIntegral_box
import Theorems.hex_20.hex_40.Thm_GroundTheory_Automorphic_RestrictedHaar_finprod_eq_prod_of_mem_box
import Theorems.hex_4f.hex_81.Thm_GroundTheory_Automorphic_RestrictedHaar_exists_finset_of_eventually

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
theorem _root_.solution [Countable ι] (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure] (hν : ∀ i, ν i (C i) = 1)
    (F : ∀ i, G i → ℂ) (hF : ∀ i, Measurable (F i)) (hF1 : ∀ᶠ i in cofinite, ∀ c ∈ C i, F i c = 1)
    (Φ : Πʳ i, [G i, (C i : Set (G i))] → ℂ) (hΦ : ∀ x, Φ x = ∏ᶠ i, F i (x i)) (hint : Integrable Φ μ) :
    HasProd (fun i ↦ ∫ y, F i y ∂ν i)
      ((μ.real {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i})⁻¹ * ∫ x, Φ x ∂μ) := by
  obtain ⟨T₀, hT₀⟩ := exists_finset_of_eventually C hF1
  have hbox : ∀ T : Finset ι, T₀ ⊆ T → ∀ x ∈ box C T, Φ x = ∏ i ∈ T, F i (x i) := by
    intro T hT x hx
    rw [hΦ x]
    exact finprod_eq_prod_of_mem_box C (fun i hi ↦ hT₀ i fun h ↦ hi (hT h)) hx
  have hU : ⋃ T : Finset ι, (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 (exists_mem_box C x)
  have hlim : Tendsto (fun T : Finset ι ↦ ∫ x in (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])), Φ x ∂μ)
      atTop (𝓝 (∫ x, Φ x ∂μ)) := by
    have := tendsto_setIntegral_of_monotone (μ := μ) (f := Φ)
      (fun T ↦ (isOpen_box C hCo T).measurableSet) (fun T T' h ↦ box_mono C h)
      (by rw [hU]; exact hint.integrableOn)
    rwa [hU, Measure.restrict_univ] at this
  have ha := (measureReal_setOf_forall_mem_pos C hCo hCc μ).ne'
  show Tendsto _ atTop _
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT
  rw [setIntegral_box C hCo hCc μ ν hν F hF T Φ (hbox T hT), ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha,
    Complex.ofReal_one, one_mul]
end GroundTheory.Automorphic.RestrictedHaar
