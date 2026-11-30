-- Prove2me | solution 1 for Erdos274.ncard_orbit_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:03.079018+00:00
-- url     : https://prove2.me/submissions/e969f174-8390-4115-a28a-bdce0e5bde5b

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_be.hex_09.Thm_Erdos274_stabilizer_subgroup_eq

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution (K : Subgroup G) (x : Ω) :
    (orbit K x).ncard = (stabilizer G x).relIndex K := by
  rw [← index_stabilizer, stabilizer_subgroup_eq]
  rfl
end Erdos274
