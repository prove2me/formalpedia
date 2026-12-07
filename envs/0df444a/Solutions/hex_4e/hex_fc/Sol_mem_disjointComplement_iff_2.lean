-- Prove2me | solution 2 for mem_disjointComplement_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:19.304653+00:00
-- url     : https://prove2.me/submissions/76b54449-bffc-4d06-825d-cfb60c1180d5

module
public import Definitions.hex_53.hex_6b.Def_LeanPool_OrderClosures_BanLat_Disjoint
public import Definitions.hex_ec.hex_4b.Def_LeanPool_OrderClosures_BanLat_Substructures_Band_Basic
public import Definitions.hex_2d.hex_1b.Def_LeanPool_OrderClosures_BanLat_Substructures_Band_DisjointComplement
set_option autoImplicit true
@[expose] public section
public section
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
omit [IsOrderedAddMonoid X] [VectorLattice X]
theorem solution {A : Set X} {x : X} :
    x ∈ Aᵈ ↔ ∀ a ∈ A, IsVLDisjoint x a := by 
  exact Iff.rfl
