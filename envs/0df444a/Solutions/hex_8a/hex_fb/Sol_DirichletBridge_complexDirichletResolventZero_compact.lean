-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:20.070619+00:00
-- url     : https://prove2.me/submissions/76bfd77b-0b03-4bb3-8177-116e51c334e2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_a1.hex_9c.Thm_DirichletBridge_complexify_compact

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
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    IsCompactOperator (complexDirichletResolventZero Ω hbdd) :=
  complexify_compact Ω (dirichletResolventZero Ω hbdd)
    (dirichletResolventZero_compact Ω hopen hbdd)
end DirichletBridge
