-- Prove2me | solution 2 for OrderIdeal.mem_principal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:27.853736+00:00
-- url     : https://prove2.me/submissions/53ab9936-361c-4677-a7e9-f690f6777539

module
public import Definitions.hex_6d.hex_a5.Def_LeanPool_OrderClosures_BanLat_Substructures_Sublattice
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
public import Definitions.hex_a6.hex_9f.Def_LeanPool_OrderClosures_BanLat_OrderUnit
public import Mathlib.Analysis.Normed.Group.Completeness
public import Definitions.hex_45.hex_70.Def_LeanPool_OrderClosures_BanLat_Substructures_Ideal
set_option autoImplicit true
@[expose] public section
public section
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
open OrderIdeal
variable (J : OrderIdeal X)
theorem solution {a x : X} :
    x ∈ principal a ↔ ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • |a| := by 
  exact Iff.rfl
