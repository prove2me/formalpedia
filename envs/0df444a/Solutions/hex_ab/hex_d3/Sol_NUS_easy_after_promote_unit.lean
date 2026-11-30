-- Prove2me | solution 1 for NUS.easy_after_promote_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:30:33.164025+00:00
-- url     : https://prove2.me/submissions/470d138e-aa73-41d9-ac17-f686bc357d3f

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_20.hex_0f.Thm_NUS_count_singleton_apply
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
    {i j : V} {ν : Multiset V} (h : IsEasyDeparture i j ν)
    (T : Finset V) (hiT : i ∉ T) (hjT : j ∈ T) :
    IsUnitRelation (fun v : {v : V // v ∉ T} => departingLive i j ν v.1) := by
  classical
  have hij : i ≠ j := by
    intro hij
    subst j
    exact hiT hjT
  rcases Nat.eq_zero_or_pos ν.card with hzero | hpos
  · have hν : ν = 0 := Multiset.card_eq_zero.mp hzero
    left
    refine ⟨⟨i, hiT⟩, ?_⟩
    funext v
    have hvj : v.1 ≠ j := fun e => v.2 (e ▸ hjT)
    simp [departingLive, hν, Pi.single_apply, hvj, Subtype.ext_iff]
  · have hle : ν.card ≤ 1 := h.2.2
    have hcard : ν.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    have hia : i ≠ a := by simpa using h.1
    by_cases haT : a ∈ T
    · left
      refine ⟨⟨i, hiT⟩, ?_⟩
      funext v
      have hvj : v.1 ≠ j := fun e => v.2 (e ▸ hjT)
      have hva : v.1 ≠ a := fun e => v.2 (e ▸ haT)
      simp [departingLive, count_singleton_apply, Pi.single_apply, hvj, hva,
        Subtype.ext_iff]
    · right; left
      refine ⟨⟨i, hiT⟩, ⟨a, haT⟩, ?_, ?_⟩
      · exact fun e => hia (congrArg Subtype.val e)
      · funext v
        have hvj : v.1 ≠ j := fun e => v.2 (e ▸ hjT)
        simp [departingLive, count_singleton_apply, Pi.single_apply, hvj,
          Subtype.ext_iff]
end NUS
