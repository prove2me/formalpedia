-- Prove2me | solution 1 for NUS.departingLive_unit_of_mem_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:23:13.373587+00:00
-- url     : https://prove2.me/submissions/fe8f4079-5910-440e-9966-99efb1af0192

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_4d.hex_72.Thm_NUS_multiset_card_le_two_cases
import Theorems.hex_65.hex_05.Thm_NUS_count_pair_apply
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
theorem _root_.solution {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hcard : ν.card ≤ 2) (hmem : j ∈ ν)
    (hne : ν ≠ {i, j}) : IsUnitRelation (departingLive i j ν) := by
  rcases multiset_card_le_two_cases ν hcard with h0 | ⟨a, ha⟩ | ⟨a, b, hab⟩
  · rw [h0] at hmem
    simp at hmem
  · subst ν
    simp only [Multiset.mem_singleton] at hmem
    subst a
    left
    refine ⟨i, ?_⟩
    ext v
    simp [departingLive, count_singleton_apply]
  · subst ν
    rw [Multiset.insert_eq_cons] at hmem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · by_cases hbi : b = i
      · subst b
        exact absurd (Multiset.pair_comm j i) hne
      · right; left
        refine ⟨i, b, Ne.symm hbi, ?_⟩
        ext v
        simp only [departingLive, Pi.add_apply, Pi.sub_apply]
        rw [count_pair_apply]
        ring
    · by_cases hai : a = i
      · subst a
        exact absurd (by simp) hne
      · right; left
        refine ⟨i, a, Ne.symm hai, ?_⟩
        ext v
        simp only [departingLive, Pi.add_apply, Pi.sub_apply]
        rw [count_pair_apply]
        ring
end NUS
