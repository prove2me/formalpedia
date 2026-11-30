-- Prove2me | solution 1 for NUS.exists_configuration_of_proper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:59.138661+00:00
-- url     : https://prove2.me/submissions/8298b7c5-ca56-4b87-9dd1-f3e916c52859

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_1f.hex_f0.Thm_NUS_proper_eq_pair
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
    {i j : V} {ν : Multiset V} (h : IsProperDeparture i j ν) :
    ∃ a b : V, ∃ c : Configuration V, ν = {a, b} ∧ c.j = j ∧ c.τ = s(a, b) := by
  obtain ⟨a, b, hab⟩ := proper_eq_pair h
  subst ν
  have hja : j ≠ a := by
    intro e
    subst a
    exact h.2.1 (by simp)
  have hjb : j ≠ b := by
    intro e
    subst b
    exact h.2.1 (by simp)
  refine ⟨a, b, ⟨j, s(a, b), ?_⟩, rfl, rfl, rfl⟩
  · simp [Sym2.mem_iff, hja, hjb]
end NUS
