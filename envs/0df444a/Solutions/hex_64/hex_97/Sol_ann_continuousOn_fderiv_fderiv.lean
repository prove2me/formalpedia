-- Prove2me | solution 1 for ann_continuousOn_fderiv_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:38.458401+00:00
-- url     : https://prove2.me/submissions/da4b8487-c72f-43c0-bb85-632784153575

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_74.hex_2e.Thm_isOpen_annulus
public import Theorems.hex_70.hex_19.Thm_ann_contDiffOn_fderiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) (annulus a b) :=
  (ann_contDiffOn_fderiv hψ).continuousOn_fderiv_of_isOpen (isOpen_annulus a b) le_rfl
