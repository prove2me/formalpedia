-- Prove2me | solution 1 for Erdos274.stab_le_iff_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:56.623359+00:00
-- url     : https://prove2.me/submissions/55250bf3-06ad-44ef-86f8-7a1837639029

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_ff.hex_aa.Thm_Erdos274_le_of_conj_le
public import Theorems.hex_7b.hex_20.Thm_Erdos274_orbitLift_smul

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable (H : Subgroup G)
variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]
variable {H L}
namespace Erdos274
theorem _root_.solution (hLH : L ≤ H) (ω : Ω) :
    H ⊓ stabilizer G ω ≤ L ↔ H ⊓ stabilizer G (orbitBase H ω) ≤ L := by
  set b := orbitBase H ω
  set y := orbitLift H ω
  have hyb : (y : G) • b = ω := orbitLift_smul H ω
  constructor
  · intro h
    refine le_of_conj_le hLH hN y.2 fun s hs ↦ h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · exact H.mul_mem (H.mul_mem y.2 (Subgroup.mem_inf.mp hs).1) (H.inv_mem y.2)
    · have hsb : s • b = b := mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).2
      rw [mem_stabilizer_iff, mul_smul, mul_smul, ← hyb, inv_smul_smul, hsb]
  · intro h
    refine le_of_conj_le hLH hN (H.inv_mem y.2) fun s hs ↦ h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · exact H.mul_mem (H.mul_mem (H.inv_mem y.2) (Subgroup.mem_inf.mp hs).1)
        (H.inv_mem (H.inv_mem y.2))
    · have hsω : s • ω = ω := mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).2
      rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hyb, hsω]
      exact inv_smul_eq_iff.mpr hyb.symm
end Erdos274
