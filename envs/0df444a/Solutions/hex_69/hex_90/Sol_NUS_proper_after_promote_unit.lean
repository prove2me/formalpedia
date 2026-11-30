-- Prove2me | solution 1 for NUS.proper_after_promote_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:30:36.122053+00:00
-- url     : https://prove2.me/submissions/f963bd1e-1f6f-421e-be23-8536e2156e2b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_65.hex_05.Thm_NUS_count_pair_apply
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} {ν : Multiset V} (h : IsProperDeparture i j ν)
    (T : Finset V) (hiT : i ∉ T) (hjT : j ∈ T)
    (hhit : ∃ u ∈ T, u ∈ ν) :
    IsUnitRelation (fun v : {v : V // v ∉ T} => departingLive i j ν v.1) := by
  classical
  have hij : i ≠ j := by
    intro hij
    subst j
    exact hiT hjT
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h.2.2
  have hia : i ≠ a := by
    intro e
    subst a
    exact h.1 (by simp)
  have hib : i ≠ b := by
    intro e
    subst b
    exact h.1 (by simp)
  rcases hhit with ⟨u, huT, huν⟩
  have habT : a ∈ T ∨ b ∈ T := by
    have huv : u = a ∨ u = b := by simpa using huν
    rcases huv with rfl | rfl
    · exact Or.inl huT
    · exact Or.inr huT
  by_cases haT : a ∈ T
  · by_cases hbT : b ∈ T
    · left
      refine ⟨⟨i, hiT⟩, ?_⟩
      funext v
      have hvj : v.1 ≠ j := fun e => v.2 (e ▸ hjT)
      have hva : v.1 ≠ a := fun e => v.2 (e ▸ haT)
      have hvb : v.1 ≠ b := fun e => v.2 (e ▸ hbT)
      simp only [departingLive, Pi.add_apply, Pi.sub_apply]
      rw [show (({a, b} : Multiset V).count v.1 : ℤ) =
        (Pi.single a (1 : ℤ) : V → ℤ) v.1 +
          (Pi.single b (1 : ℤ) : V → ℤ) v.1 by exact count_pair_apply a b v.1]
      simp [Pi.single_apply, hvj, hva, hvb, Subtype.ext_iff]
    · right; left
      refine ⟨⟨i, hiT⟩, ⟨b, hbT⟩, ?_, ?_⟩
      · exact fun e => hib (congrArg Subtype.val e)
      · funext v
        have hvj : v.1 ≠ j := fun e => v.2 (e ▸ hjT)
        have hva : v.1 ≠ a := fun e => v.2 (e ▸ haT)
        simp only [departingLive, Pi.add_apply, Pi.sub_apply]
        rw [show (({a, b} : Multiset V).count v.1 : ℤ) =
          (Pi.single a (1 : ℤ) : V → ℤ) v.1 +
            (Pi.single b (1 : ℤ) : V → ℤ) v.1 by exact count_pair_apply a b v.1]
        simp [Pi.single_apply, hvj, hva, Subtype.ext_iff]
  · have hbT : b ∈ T := habT.resolve_left haT
    right; left
    refine ⟨⟨i, hiT⟩, ⟨a, haT⟩, ?_, ?_⟩
    · exact fun e => hia (congrArg Subtype.val e)
    · funext v
      have hvj : v.1 ≠ j := fun e => v.2 (e ▸ hjT)
      have hvb : v.1 ≠ b := fun e => v.2 (e ▸ hbT)
      simp only [departingLive, Pi.add_apply, Pi.sub_apply]
      rw [show (({a, b} : Multiset V).count v.1 : ℤ) =
        (Pi.single a (1 : ℤ) : V → ℤ) v.1 +
          (Pi.single b (1 : ℤ) : V → ℤ) v.1 by exact count_pair_apply a b v.1]
      simp [Pi.single_apply, hvj, hvb, Subtype.ext_iff]
end NUS
