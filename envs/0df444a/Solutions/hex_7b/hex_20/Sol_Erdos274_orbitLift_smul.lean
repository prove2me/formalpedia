-- Prove2me | solution 1 for Erdos274.orbitLift_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:23.122455+00:00
-- url     : https://prove2.me/submissions/c942da60-b710-406e-a785-844bab046db0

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
variable (H : Subgroup G)
namespace Erdos274
theorem _root_.solution (ω : Ω) : orbitLift H ω • orbitBase H ω = ω :=
  (exists_smul_orbitBase H ω).choose_spec
end Erdos274
