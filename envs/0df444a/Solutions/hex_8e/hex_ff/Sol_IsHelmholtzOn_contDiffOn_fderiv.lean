-- Prove2me | solution 1 for IsHelmholtzOn.contDiffOn_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:41:59.469844+00:00
-- url     : https://prove2.me/submissions/cfef7fff-ff86-41b1-bda3-303f1d5cd700

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
namespace IsHelmholtzOn
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContDiffOn ℝ 1 (fderiv ℝ ψ) (ball 0 R) :=
  hψ.1.fderiv_of_isOpen isOpen_ball (by norm_num)
end IsHelmholtzOn
