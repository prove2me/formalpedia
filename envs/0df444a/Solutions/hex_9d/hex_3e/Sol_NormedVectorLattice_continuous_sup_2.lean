-- Prove2me | solution 2 for NormedVectorLattice.continuous_sup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:15.040731+00:00
-- url     : https://prove2.me/submissions/0cbb169f-b28a-4f93-b37a-85cf1e0ab168

module
public import Definitions.hex_c3.hex_ac.Def_LeanPool_OrderClosures_BanLat_Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Order.MonotoneConvergence
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
set_option autoImplicit true
@[expose] public section
public section
open NormedVectorLattice
variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedVectorLattice X]
theorem solution : Continuous (fun p : X × X => p.1 ⊔ p.2) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
