-- Prove2me | solution 1 for conf_setup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:34.017141+00:00
-- url     : https://prove2.me/submissions/5f63b360-ae33-470a-bc99-14cee88e9cae

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_6a.hex_e9.Thm_exists_holomorphic_inverse
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) :
    ∃ g : ℂ → ℂ, IsOpen (G '' ball 0 1) ∧ DifferentiableOn ℂ g (G '' ball 0 1) ∧
      MapsTo g (G '' ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) R0, g (G z) = z) ∧
      (∀ w ∈ G '' ball 0 1, G (g w) = w) := by
  have hBo : IsOpen (ball (0 : ℂ) R0) := isOpen_ball
  have hBc : IsPreconnected (ball (0 : ℂ) R0) := (convex_ball _ _).isPreconnected
  have hD1 : ball (0 : ℂ) 1 ⊆ ball 0 R0 := ball_subset_ball hR0.le
  obtain ⟨g, hgd, -, hgG, hGg⟩ := exists_holomorphic_inverse hBo hBc hG hinj
  refine ⟨g, isOpen_image_of_injOn hBo hBc hG hinj hD1 isOpen_ball,
    hgd.mono (image_mono hD1), ?_, hgG, fun w hw => hGg w (image_mono hD1 hw)⟩
  rintro _ ⟨η, hη, rfl⟩
  rw [hgG η (hD1 hη)]; exact hη
