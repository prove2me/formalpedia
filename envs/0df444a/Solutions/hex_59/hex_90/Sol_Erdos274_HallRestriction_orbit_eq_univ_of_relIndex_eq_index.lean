-- Prove2me | solution 1 for Erdos274.HallRestriction.orbit_eq_univ_of_relIndex_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:11.305289+00:00
-- url     : https://prove2.me/submissions/5a4399b1-c6db-4736-acc6-c321bf81eec0

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_5e.hex_82.Thm_Erdos274_ncard_orbit_subgroup


set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable [Finite G]
namespace Erdos274.HallRestriction
theorem _root_.solution {K X : Subgroup G}
    (h : X.relIndex K = X.index) :
    orbit K ((1 : G) : G ⧸ X) = Set.univ := by
  have h1 : (orbit K ((1 : G) : G ⧸ X)).ncard = X.index := by
    have h0 : (orbit K ((1 : G) : G ⧸ X)).ncard = (stabilizer G ((1 : G) : G ⧸ X)).relIndex K :=
      ncard_orbit_subgroup K ((1 : G) : G ⧸ X)
    rw [h0, stabilizer_quotient, h]
  refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
  have h2 : (Set.univ : Set (G ⧸ X)).ncard = (orbit K ((1 : G) : G ⧸ X)).ncard := by
    rw [Set.ncard_univ, h1, Subgroup.index_eq_card]
  exact h2.le
end Erdos274.HallRestriction
