-- Prove2me | solution 1 for DirichletBridge.coreValue_eq_zero_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:47.959115+00:00
-- url     : https://prove2.me/submissions/da960e47-b230-4c64-a8db-09aaddd81f5e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7b.hex_c6.Thm_l2NormSq_pos_of_ne_zero


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (u : SmoothCore Ω)
    (hu : coreValue Ω u = 0) : (u : ℂ → ℝ) = 0 := by
  by_contra h
  have hpos := l2NormSq_pos_of_ne_zero u.property.1.continuous h
  rw [l2NormSq_core, hu, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero] at hpos
  exact lt_irrefl 0 hpos
end DirichletBridge
