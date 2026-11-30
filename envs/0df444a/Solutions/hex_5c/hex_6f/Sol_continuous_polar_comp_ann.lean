-- Prove2me | solution 1 for continuous_polar_comp_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:07.942216+00:00
-- url     : https://prove2.me/submissions/af82abe7-9342-40f7-b937-d21a144c9249

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus
public import Theorems.hex_de.hex_5e.Thm_ann_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) {ρ : ℝ} (hρ : |ρ| ∈ Ioo a b) :
    Continuous fun θ : ℝ => ψ ((ρ : ℂ) * cexp (θ * I)) :=
  (ann_continuousOn hψ).comp_continuous (by fun_prop) fun θ => polar_mem_annulus θ hρ
