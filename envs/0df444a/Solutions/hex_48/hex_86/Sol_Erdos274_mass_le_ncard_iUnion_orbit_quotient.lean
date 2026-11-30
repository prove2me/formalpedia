-- Prove2me | solution 1 for Erdos274.mass_le_ncard_iUnion_orbit_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:35.567218+00:00
-- url     : https://prove2.me/submissions/d671e8ee-9cd1-4dff-880c-a0c0756fcc8e

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_0f.hex_ed.Thm_Erdos274_mass_le_ncard_iUnion_orbit
public import Theorems.hex_dc.hex_ed.Thm_Erdos274_card_stabilizer_quotient
public import Theorems.hex_fc.hex_e2.Thm_Subgroup_PrimeNormalChain_of_isSolvable


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution [Finite G] [Group.IsSolvable G]
    (X : Subgroup G) {κ : Type w} [Fintype κ] (ω : κ → G ⧸ X) (K : κ → Subgroup G)
    (hcop : ∀ i, Nat.Coprime (orbit (K i) (ω i)).ncard (Nat.card X)) :
    mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
      (⋃ i, orbit (K i) (ω i)).ncard :=
  mass_le_ncard_iUnion_orbit (Subgroup.PrimeNormalChain.of_isSolvable G) κ ω K
    (fun _ ↦ le_top) fun i x _ ↦ by
      rw [top_inf_eq, card_stabilizer_quotient]
      exact hcop i
end Erdos274
