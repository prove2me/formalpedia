-- Prove2me | solution 1 for Scott1980.Neighborhood.funCons_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:21.293128+00:00
-- url     : https://prove2.me/submissions/013483bd-fb7e-4140-a530-33430a1ab529

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_5e.hex_e4.Thm_Scott1980_Neighborhood_stepFun_funListOf_nonempty_iff
import Theorems.hex_9b.hex_a2.Thm_Scott1980_Neighborhood_bitSelect_sublist
import Theorems.hex_92.hex_84.Thm_Scott1980_Neighborhood_exists_bitSelect_lt
import Theorems.hex_7c.hex_8d.Thm_Scott1980_Neighborhood_antecedent_cons_iff
import Theorems.hex_65.hex_7f.Thm_Scott1980_Neighborhood_funConsequent_eq
import Theorems.hex_dd.hex_30.Thm_Domain_Recursive_decodeList_length_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) :
    (stepFun (funListOf P₀ P₁ (decodeList c)) : Set (ApproximableMap V₀ V₁)).Nonempty ↔
      ∀ b, b < 2 ^ c →
        V₀.mem (interFrom P₀ V₀.master ((bitSelect (decodeList c) b).map (fun e => e.unpair.1))) →
          V₁.mem (interFrom P₁ V₁.master ((bitSelect (decodeList c) b).map (fun e => e.unpair.2))) := by
  rw [stepFun_funListOf_nonempty_iff]
  constructor
  · intro h b hb hant0
    have hsub : (bitSelect (decodeList c) b).Sublist (decodeList c) := bitSelect_sublist _ _
    have hcons := h _ hsub ((antecedent_cons_iff P₀ (bitSelect (decodeList c) b)).mpr hant0)
    rwa [funConsequent_eq P₁] at hcons
  · intro h sub hsub hant
    obtain ⟨b, hb, heq⟩ := exists_bitSelect_lt hsub
    have hb' : b < 2 ^ c :=
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (Nat.le_succ 1) (decodeList_length_le c))
    have hcons := h b hb' (by rw [heq]; exact (antecedent_cons_iff P₀ sub).mp hant)
    rw [heq, ← funConsequent_eq P₁] at hcons
    exact hcons
end Scott1980.Neighborhood
