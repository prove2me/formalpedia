-- Prove2me | solution 1 for Erdos274.ncard_eq_sum_ncard_label
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:48.769381+00:00
-- url     : https://prove2.me/submissions/e9421337-3ed6-4651-9ca8-da4dc0793280

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_92.hex_79.Thm_Erdos274_ncard_eq_sum_set_fibers


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution {γ : Type*} [Fintype γ] [Finite Ω]
    (S : Set Ω) (f : Ω → γ) : S.ncard = ∑ c : γ, (S ∩ {x | f x = c}).ncard := by
  exact ncard_eq_sum_set_fibers S f
end Erdos274
