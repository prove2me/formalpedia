-- Prove2me | solution 1 for DirichletBridge.finrank_complexified_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:05.116791+00:00
-- url     : https://prove2.me/submissions/79fab594-a892-4370-816e-bd84f942db26

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (μ : ℝ)
    [Module.Finite ℝ (Module.End.eigenspace T.toLinearMap μ)] :
    Module.finrank ℂ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
  let e := eigenspaceReImEquiv Ω T μ
  letI : Module.Finite ℝ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  letI : Module.Finite ℂ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hdim := e.finrank_eq
  have hreal :
      Module.finrank ℝ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) =
        2 * Module.finrank ℂ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) :=
    finrank_real_of_complex _
  simp only [Module.finrank_prod] at hdim
  omega
end DirichletBridge
