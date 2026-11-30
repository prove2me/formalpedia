-- Prove2me | solution 1 for commutator_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:33:37.53953+00:00
-- url     : https://prove2.me/submissions/e6c2472b-b06b-40fb-8550-398d75b90393

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem solution {R : Type*} [Ring R] [Algebra ℝ R]
    (X Y : R) (a b c d : ℝ) :
    (a • X + b • Y) * (c • X + d • Y) - (c • X + d • Y) * (a • X + b • Y)
      = (a * d - b * c) • (X * Y - Y * X) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module
