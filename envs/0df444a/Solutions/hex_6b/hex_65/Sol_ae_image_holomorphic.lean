-- Prove2me | solution 1 for ae_image_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:25.664616+00:00
-- url     : https://prove2.me/submissions/35897bd0-f839-445c-af2c-31bd3db74e6b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {s : Set ℂ} {G g : ℂ → ℂ} (hs : MeasurableSet s)
    (hGs : MeasurableSet (G '' s)) (hG : DifferentiableOn ℝ G s) (hgG : ∀ η ∈ s, g (G η) = η) {p q : ℂ → ℝ}
    (h : ∀ᵐ η ∂(volume.restrict s), p (G η) = q η) :
    p =ᵐ[volume.restrict (G '' s)] fun z => q (g z) := by
  have h1 := (ae_restrict_iff' hs).1 h
  rw [ae_iff] at h1
  set N := {η | ¬(η ∈ s → p (G η) = q η)}
  have hNs : N ⊆ s := fun η hη => by
    by_contra hc; exact hη fun h => absurd h hc
  have hGN : volume (G '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hG.mono hNs) h1
  refine (ae_restrict_iff' hGs).2 ?_
  rw [ae_iff]
  refine measure_mono_null ?_ hGN
  intro z hz
  simp only [mem_setOf_eq, Classical.not_imp] at hz
  obtain ⟨⟨η, hη, rfl⟩, hne⟩ := hz
  refine ⟨η, fun h' => hne ?_, rfl⟩
  rw [hgG η hη]; exact h' hη
