-- Prove2me | solution 1 for IsHelmholtzOn.hasFDerivAt_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:48:40.914772+00:00
-- url     : https://prove2.me/submissions/90899d1f-31cf-4e52-acfe-bd7528c70e5f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8e.hex_ff.Thm_IsHelmholtzOn_contDiffOn_fderiv
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
namespace IsHelmholtzOn
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z :=
  ((hψ.contDiffOn_fderiv.differentiableOn (by norm_num)).differentiableAt
    (isOpen_ball.mem_nhds hz)).hasFDerivAt
end IsHelmholtzOn
