-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:03.145308+00:00
-- url     : https://prove2.me/submissions/19ce1092-209c-4098-8064-60cc2637dd58

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_d1.hex_a5.Thm_DirichletBridge_dirichletResolventZero_injective
public import Theorems.hex_77.hex_c8.Thm_DirichletBridge_complexify_injective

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
    Function.Injective (complexDirichletResolventZero Ω hbdd) :=
  complexify_injective Ω (dirichletResolventZero Ω hbdd)
    (dirichletResolventZero_injective Ω hopen hbdd)
end DirichletBridge
