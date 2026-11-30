-- Prove2me | solution 1 for DirichletBridge.complexify_hasEigenvalue_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:13.001747+00:00
-- url     : https://prove2.me/submissions/e9da0b13-442d-4b9f-852a-f2d8851691c0

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_aa.hex_e8.Thm_DirichletBridge_complexify_symmetric

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (hT : T.IsSymmetric)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (complexify Ω T).toLinearMap μ) :
    (μ.re : ℂ) = μ := by
  exact Complex.conj_eq_iff_re.mp
    ((complexify_symmetric Ω T hT).conj_eigenvalue_eq_self hμ)
end DirichletBridge
