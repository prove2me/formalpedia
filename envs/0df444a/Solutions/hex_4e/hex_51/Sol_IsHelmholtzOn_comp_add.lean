-- Prove2me | solution 1 for IsHelmholtzOn.comp_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:04.74272+00:00
-- url     : https://prove2.me/submissions/d957ca46-d7db-49e3-a380-8c2a5cc0e357

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
namespace IsHelmholtzOn
theorem _root_.solution {k : ℝ} {u : ℂ → ℂ} {Ω : Set ℂ} (h : IsHelmholtzOn k u Ω) (c : ℂ) :
    IsHelmholtzOn k (fun z => u (c + z)) ((fun z => c + z) ⁻¹' Ω) := by
  refine ⟨h.1.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz, fun z hz => ?_⟩
  have e := h.2 (c + z) hz
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at e ⊢
  simp only [iteratedFDeriv_comp_add_left] at *
  exact e
end IsHelmholtzOn
