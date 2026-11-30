-- Prove2me | solution 1 for VectorSublattice.isSublattice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:24:49.914799+00:00
-- url     : https://prove2.me/submissions/32ca9924-4585-4037-91fc-55ec231bab50

module
public import Definitions.hex_53.hex_6b.Def_LeanPool_OrderClosures_BanLat_Disjoint
public import Definitions.hex_8e.hex_1e.Def_LeanPool_OrderClosures_BanLat_LLexpr
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Order.Sublattice
public import Mathlib.Order.SupClosed
public import Definitions.hex_6d.hex_a5.Def_LeanPool_OrderClosures_BanLat_Substructures_Sublattice

set_option autoImplicit true
@[expose] public section
public section
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
open VectorSublattice
variable (Y : VectorSublattice X)
namespace VectorSublattice
theorem _root_.solution : IsSublattice (Y : Set X) where
  supClosed := by intro _ ha _ hb; exact sup_mem Y ha hb
  infClosed := by intro _ ha _ hb; exact inf_mem Y ha hb
end VectorSublattice
