-- Prove2me | solution 1 for ann_contDiffOn_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:53:19.324378+00:00
-- url     : https://prove2.me/submissions/10e91672-e542-4166-a135-54236b03962a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_74.hex_2e.Thm_isOpen_annulus

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContDiffOn ℝ 1 (fderiv ℝ ψ) (annulus a b) :=
  hψ.1.fderiv_of_isOpen (isOpen_annulus a b) (by norm_num)
