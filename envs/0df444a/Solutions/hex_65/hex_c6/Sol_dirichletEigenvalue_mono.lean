-- Prove2me | solution 1 for dirichletEigenvalue_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:15.050407+00:00
-- url     : https://prove2.me/submissions/3f30839a-a023-4496-8a2d-315656ad56c6

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2f.hex_a6.Thm_dirichletEigenvalue_le_succ

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
theorem _root_.solution (Ω : Set ℂ) : Monotone (dirichletEigenvalue Ω) :=
  monotone_nat_of_le_succ (dirichletEigenvalue_le_succ Ω)
