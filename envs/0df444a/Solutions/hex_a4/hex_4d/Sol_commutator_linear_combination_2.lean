-- Prove2me | solution 2 for commutator_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:28.440247+00:00
-- url     : https://prove2.me/submissions/04985327-6e37-4ca5-9f66-8ce5d263ec01

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
theorem _root_.solution {R : Type*} [Ring R] [Algebra ℝ R]
    (X Y : R) (a b c d : ℝ) :
    (a • X + b • Y) * (c • X + d • Y) - (c • X + d • Y) * (a • X + b • Y)
      = (a * d - b * c) • (X * Y - Y * X) := by
  simp only [add_mul, mul_add, smul_mul_smul, smul_sub, sub_smul, mul_comm d a, mul_comm c b]
  abel_nf
  simp only [mul_comm c a, mul_comm d b]
  abel
