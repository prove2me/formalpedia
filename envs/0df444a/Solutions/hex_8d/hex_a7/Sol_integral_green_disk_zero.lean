-- Prove2me | solution 1 for integral_green_disk_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:26.999578+00:00
-- url     : https://prove2.me/submissions/4ddc175d-8ce0-481d-81f5-ab7f39c519d6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3c.hex_e2.Thm_P2M_integral_green_disk_zero__146981666de2

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall (0 : ℂ) 1 ⊆ O)
    {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O) (hΨ2 : ContDiffOn ℝ 2 Ψ (ball 0 1))
    (hW : ContDiffOn ℝ 2 W O) {M : ℝ}
    (hΔΨ : ∀ z ∈ ball (0 : ℂ) 1, |Laplacian.laplacian Ψ z| ≤ M)
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, Ψ z = 0 ∧ fderiv ℝ Ψ z = 0) :
    ∫ z in ball (0 : ℂ) 1, (Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z) =
      0 :=
  integral_green_disk_zero' hO hDO hΨ1 hΨ2 hW hΔΨ fun v z hz => by
    obtain ⟨a, b⟩ := h0 z hz
    simp [greenJ, a, b]
