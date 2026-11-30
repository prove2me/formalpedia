-- Prove2me | solution 1 for DirichletBridge.value_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:44.520964+00:00
-- url     : https://prove2.me/submissions/5fd51787-279a-493f-be58-751db3100d19

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_74.hex_9c.Thm_DirichletBridge_value_eq_zero_imp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) : Function.Injective (value Ω) := by
  intro u w huw
  apply sub_eq_zero.mp
  apply value_eq_zero_imp Ω (u - w)
  rw [map_sub, huw, sub_self]
end DirichletBridge
