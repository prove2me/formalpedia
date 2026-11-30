-- Prove2me | solution 1 for ae_pullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:28.884163+00:00
-- url     : https://prove2.me/submissions/f7afe9c7-d7a3-41af-88f8-74f4cc69e308

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution {g : ℂ → ℂ} (hΩ : IsOpen (G '' ball 0 1))
    (hgd : DifferentiableOn ℂ g (G '' ball 0 1)) (hgG : ∀ z ∈ ball (0 : ℂ) 1, g (G z) = z)
    {F : ℂ → ℝ} (hF : F =ᵐ[volume.restrict (G '' ball 0 1)] 0) :
    ∀ᵐ η ∂(volume.restrict (ball (0 : ℂ) 1)), F (G η) = 0 := by
  have h1 := (ae_restrict_iff' hΩ.measurableSet).1 hF
  rw [ae_iff] at h1
  set N := {z | ¬(z ∈ G '' ball 0 1 → F z = (0 : ℂ → ℝ) z)}
  have hNs : N ⊆ G '' ball 0 1 := fun z hz => by
    by_contra hc; exact hz fun h => absurd h hc
  have hgN : volume (g '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hgd.mono hNs).restrictScalars ℝ) h1
  refine (ae_restrict_iff' measurableSet_ball).2 ?_
  rw [ae_iff]
  refine measure_mono_null ?_ hgN
  intro η hη
  simp only [mem_setOf_eq, Classical.not_imp] at hη
  obtain ⟨hηb, hne⟩ := hη
  refine ⟨G η, ?_, hgG η hηb⟩
  simp only [N, mem_setOf_eq, Classical.not_imp, Pi.zero_apply]
  exact ⟨mem_image_of_mem G hηb, hne⟩
