-- Prove2me | solution 1 for Erdos274.stab_inf_le_iff_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:22.389358+00:00
-- url     : https://prove2.me/submissions/5c57b6db-3f3c-48ba-b6fe-31a44cf7c5df

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_ff.hex_aa.Thm_Erdos274_le_of_conj_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]
namespace Erdos274
theorem _root_.solution (hLH : L ≤ H) {K : Subgroup G} (hKH : K ≤ H) (k : K) (ω : Ω) :
    stabilizer G ((k : G) • ω) ⊓ K ≤ L ↔ stabilizer G ω ⊓ K ≤ L := by
  constructor
  · intro h
    refine le_of_conj_le hLH hN (hKH k.2) fun s hs ↦ h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · have hsω : s • ω = ω := mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).1
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hsω]
    · exact K.mul_mem (K.mul_mem k.2 (Subgroup.mem_inf.mp hs).2) (K.inv_mem k.2)
  · intro h
    refine le_of_conj_le hLH hN (H.inv_mem (hKH k.2)) fun s hs ↦
      h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · have hsω : s • ((k : G) • ω) = (k : G) • ω :=
        mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).1
      rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hsω, inv_smul_smul]
    · exact K.mul_mem (K.mul_mem (K.inv_mem k.2) (Subgroup.mem_inf.mp hs).2)
        (K.inv_mem (K.inv_mem k.2))
end Erdos274
