-- Prove2me | solution 1 for Erdos274.ncard_orbit_inf_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:26.028407+00:00
-- url     : https://prove2.me/submissions/a1608a81-31cc-4baf-a33e-98756fed06e9

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_bc.hex_f5.Thm_Erdos274_relIndex_eq_one_or_of_prime
public import Theorems.hex_30.hex_11.Thm_Erdos274_card_orbit_inf_mul_relIndex
public import Theorems.hex_eb.hex_28.Thm_Erdos274_relIndex_eq_of_not_le
public import Theorems.hex_a2.hex_24.Thm_Erdos274_stab_inf_le_iff_smul

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]
namespace Erdos274
theorem _root_.solution (hLH : L ≤ H) (hq : (L.relIndex H).Prime) {K : Subgroup G}
    (hKH : K ≤ H) (k : K) (ω : Ω) :
    (orbit (K ⊓ L : Subgroup G) ((k : G) • ω)).ncard =
      (orbit (K ⊓ L : Subgroup G) ω).ncard := by
  have e1 := card_orbit_inf_mul_relIndex K L ((k : G) • ω)
  have e2 := card_orbit_inf_mul_relIndex K L ω
  have hO : orbit K ((k : G) • ω) = orbit K ω := by
    rw [← Subgroup.smul_def]
    exact orbit_smul k ω
  have hr : L.relIndex (stabilizer G ((k : G) • ω) ⊓ K) =
      L.relIndex (stabilizer G ω ⊓ K) := by
    have key := stab_inf_le_iff_smul hLH hKH k ω
    by_cases hB : stabilizer G ω ⊓ K ≤ L
    · rw [Subgroup.relIndex_eq_one.mpr hB, Subgroup.relIndex_eq_one.mpr (key.mpr hB)]
    · rw [relIndex_eq_of_not_le hq (inf_le_right.trans hKH) hB,
        relIndex_eq_of_not_le hq (inf_le_right.trans hKH) fun h ↦ hB (key.mp h)]
  rw [hO, hr] at e1
  have hK0 : 0 < L.relIndex K := by
    rcases relIndex_eq_one_or_of_prime hKH hN hq with h | h <;> rw [h]
    · exact one_pos
    · exact hq.pos
  exact Nat.eq_of_mul_eq_mul_right hK0 (e1.trans e2.symm)
end Erdos274
