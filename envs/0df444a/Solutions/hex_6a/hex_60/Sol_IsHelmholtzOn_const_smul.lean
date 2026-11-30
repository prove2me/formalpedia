-- Prove2me | solution 1 for IsHelmholtzOn.const_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:07:39.173026+00:00
-- url     : https://prove2.me/submissions/883463f7-90f9-4103-9b4f-969e11637a40

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
namespace IsHelmholtzOn
theorem _root_.solution {k : ℝ} {ψ : ℂ → ℂ} (hψ : IsHelmholtzOn k ψ univ) (c : ℂ) :
    IsHelmholtzOn k (c • ψ) univ := by
  refine ⟨hψ.1.const_smul c, fun z hz => ?_⟩
  have h1 : ContDiffAt ℝ 2 ψ z := hψ.1.contDiffAt (isOpen_univ.mem_nhds hz)
  rw [InnerProductSpace.laplacian_smul _ h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hψ.2 z hz
end IsHelmholtzOn
