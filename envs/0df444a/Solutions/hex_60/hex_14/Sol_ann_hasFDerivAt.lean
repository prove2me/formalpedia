-- Prove2me | solution 1 for ann_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:33.08275+00:00
-- url     : https://prove2.me/submissions/46ef9d07-d06e-4683-905b-26fb2b66a988

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_74.hex_2e.Thm_isOpen_annulus

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) {z : ℂ}
    (hz : z ∈ annulus a b) : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
  ((hψ.1.differentiableOn (by norm_num)).differentiableAt ((isOpen_annulus a b).mem_nhds hz)).hasFDerivAt
