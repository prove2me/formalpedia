-- Prove2me | solution 1 for Erdos274.relIndex_eq_one_or_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:13.052866+00:00
-- url     : https://prove2.me/submissions/a1ad2e1f-5f48-4edd-b7d5-1bb8ced534b1

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution {H L A : Subgroup G} (hAH : A ≤ H)
    (hN : (L.subgroupOf H).Normal) (hq : (L.relIndex H).Prime) :
    L.relIndex A = 1 ∨ L.relIndex A = L.relIndex H := by
  have hdvd : L.relIndex A ∣ L.relIndex H := by
    rw [← Subgroup.relIndex_subgroupOf hAH]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  exact (Nat.dvd_prime hq).mp hdvd
end Erdos274
