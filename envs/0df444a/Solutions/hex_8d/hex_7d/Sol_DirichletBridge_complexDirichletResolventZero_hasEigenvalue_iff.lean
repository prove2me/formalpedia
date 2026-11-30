-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_hasEigenvalue_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:21.575837+00:00
-- url     : https://prove2.me/submissions/89a3447f-99d8-44c4-ba41-188faf825738

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6f.hex_77.Thm_DirichletBridge_complexify_hasEigenvalue_iff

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
    (hbdd : Bornology.IsBounded Ω) (μ : ℝ) :
    Module.End.HasEigenvalue (complexDirichletResolventZero Ω hbdd).toLinearMap (μ : ℂ) ↔
      Module.End.HasEigenvalue (dirichletResolventZero Ω hbdd).toLinearMap μ :=
  complexify_hasEigenvalue_iff Ω (dirichletResolventZero Ω hbdd) μ
end DirichletBridge
