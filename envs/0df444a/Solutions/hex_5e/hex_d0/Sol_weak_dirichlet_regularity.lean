-- Prove2me | solution 1 for weak_dirichlet_regularity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:57.762072+00:00
-- url     : https://prove2.me/submissions/df6607f2-aef5-420f-a832-a6c7c16bda96

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_c1.hex_44.Thm_weak_dirichlet_regularity_proof


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hDU : closedBall (0 : ℂ) r ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (u : ℂ → ℝ) (hu : MemLp u 2 (volume.restrict (F '' ball 0 r)))
    (hw : WeakDirichletHelmholtz F r k u) :
    ∃ (V : Set ℂ) (φ : ℂ → ℝ), IsOpen V ∧ F '' closedBall 0 r ⊆ V ∧ ContDiffOn ℝ 1 φ V ∧
      ContDiffOn ℝ 2 φ (F '' ball 0 r) ∧
      (∀ z ∈ F '' ball 0 r, Laplacian.laplacian φ z + k ^ 2 * φ z = 0) ∧
      (∀ z ∈ F '' sphere 0 r, φ z = 0) ∧ u =ᵐ[volume.restrict (F '' ball 0 r)] φ :=
  weak_dirichlet_regularity_proof F U hU hr hDU hF hinj u hu hw
