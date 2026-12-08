-- Prove2me | solution 3 for dirichletEigenvalue_eq_minmax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:52.122354+00:00
-- url     : https://prove2.me/submissions/3d42d56d-162b-4e65-ab0a-70887e9aa4c7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem solution (Ω : Set ℂ) (j : ℕ) :
    dirichletEigenvalue Ω j = minmax (testFunctions Ω) rayleigh j := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold dirichletEigenvalue; try unfold minmax; try unfold testFunctions; first | rfl | omega | ring | norm_num | simp_all | grind)
