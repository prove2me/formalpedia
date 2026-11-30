-- Prove2me | solution 1 for Erdos274.mem_orbit_inf_of_label
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:40.650034+00:00
-- url     : https://prove2.me/submissions/ab139460-d4b7-4571-ba22-0fa2898b5b6a

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_30.hex_11.Thm_Erdos274_card_orbit_inf_mul_relIndex
public import Theorems.hex_ae.hex_76.Thm_Erdos274_stab_le_iff_base
public import Theorems.hex_df.hex_70.Thm_Erdos274_orbitLabel_smul
public import Theorems.hex_eb.hex_28.Thm_Erdos274_relIndex_eq_of_not_le
public import Theorems.hex_c4.hex_85.Thm_Erdos274_stab_le_of_dvd
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]
namespace Erdos274
theorem _root_.solution [Finite Ω] (hLH : L ≤ H) (hq : (L.relIndex H).Prime)
    {K : Subgroup G} (hKH : K ≤ H) {x y : Ω} (hy : y ∈ orbit K x)
    (hcop : Nat.Coprime (orbit K x).ncard (Nat.card (H ⊓ stabilizer G x : Subgroup G)))
    (hlab : orbitLabel H L y = orbitLabel H L x) : y ∈ orbit (K ⊓ L : Subgroup G) x := by
  obtain ⟨k, rfl⟩ := hy
  dsimp only at hlab ⊢
  by_cases hKL : K ≤ L
  · exact ⟨⟨k, Subgroup.mem_inf.mpr ⟨k.2, hKL k.2⟩⟩, by simp [Subgroup.smul_def]⟩
  have hrK := relIndex_eq_of_not_le hq hKH hKL
  have e := card_orbit_inf_mul_relIndex K L x
  by_cases hs : stabilizer G x ⊓ K ≤ L
  · rw [hrK, Subgroup.relIndex_eq_one.mpr hs, one_mul] at e
    have hc := stab_le_of_dvd hq x hcop (Dvd.intro_left _ e)
    have hcb := (stab_le_iff_base hLH x).mp hc
    have hk : (⟨k, hKH k.2⟩ : H) • x = k • x := by simp [Subgroup.smul_def]
    rw [← hk, orbitLabel_smul hcb] at hlab
    have h1 : ((⟨k, hKH k.2⟩ : H) : H ⧸ L.subgroupOf H) = 1 := mul_eq_right.mp hlab
    have hkL : (k : G) ∈ L :=
      (QuotientGroup.eq_one_iff (N := L.subgroupOf H) (⟨k, hKH k.2⟩ : H)).mp h1
    exact ⟨⟨k, Subgroup.mem_inf.mpr ⟨k.2, hkL⟩⟩, by simp [Subgroup.smul_def]⟩
  · rw [hrK, relIndex_eq_of_not_le hq (inf_le_right.trans hKH) hs] at e
    have hcard : (orbit (K ⊓ L : Subgroup G) x).ncard = (orbit K x).ncard :=
      Nat.eq_of_mul_eq_mul_right hq.pos (e.trans (mul_comm _ _))
    have hsub : orbit (K ⊓ L : Subgroup G) x ⊆ orbit K x := by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨n, (Subgroup.mem_inf.mp n.2).1⟩, by simp [Subgroup.smul_def]⟩
    have heq : orbit (K ⊓ L : Subgroup G) x = orbit K x :=
      Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
    rw [heq]
    exact mem_orbit x k
end Erdos274
