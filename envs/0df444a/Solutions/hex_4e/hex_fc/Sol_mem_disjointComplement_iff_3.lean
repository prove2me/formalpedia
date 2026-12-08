-- Prove2me | solution 3 for mem_disjointComplement_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:14.554483+00:00
-- url     : https://prove2.me/submissions/61c0dd6d-1dd1-4f0a-ad77-5d12c2e8050f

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsVLDisjoint; first | tauto | simp_all | grind | aesop)
