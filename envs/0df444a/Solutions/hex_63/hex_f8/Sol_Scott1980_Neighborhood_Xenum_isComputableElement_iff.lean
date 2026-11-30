-- Prove2me | solution 1 for Scott1980.Neighborhood.Xenum_isComputableElement_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:38.181412+00:00
-- url     : https://prove2.me/submissions/f49dfcd7-d8bb-461e-ad33-5c328e53e3d8

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_eb.hex_a2.Thm_Scott1980_Neighborhood_mem_Xenum_iff
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_95.hex_fb.Thm_Domain_Recursive_REPred_forall_mem_decodeList
import Theorems.hex_de.hex_eb.Thm_Domain_Recursive_REPred_of_iff
import Theorems.hex_d5.hex_c2.Thm_Domain_Recursive_REPred_or
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_be.hex_f6.Thm_Domain_Recursive_RecDecidable_natEq
import Theorems.hex_36.hex_11.Thm_Domain_Recursive_RecDecidable_not
import Theorems.hex_c2.hex_b0.Thm_Domain_Recursive_RecDecidable_of_iff
import Theorems.hex_fe.hex_fa.Thm_Domain_Recursive_RecDecidable_or
import Theorems.hex_44.hex_36.Thm_Domain_Recursive_RecDecidable_re
import Theorems.hex_15.hex_d4.Thm_Domain_Recursive_decodeList_succ
import Theorems.hex_0d.hex_04.Thm_Domain_Recursive_decodeList_zero
import Theorems.hex_59.hex_12.Thm_Domain_Recursive_primrec_id
import Theorems.hex_73.hex_d8.Thm_P2M_Domain_Recursive_RecDecidable__re_27223779b715


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (gN : ℕ → ℕ) (hgNp : Nat.Primrec gN)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (φ : (funSpace V₀ V₁).Element) :
    REPred (fun c => φ.mem (Xenum P₀ P₁ gN c)) ↔ IsComputableMap P₀ P₁ (toApproxMap φ) := by
  -- `IsComputableMap` unfolds (def-eq) to r.e.-ness of `R' s = φ ∋ [X₀_{s.1}, X₁_{s.2}]`.
  have hbridge := mem_Xenum_iff P₀ P₁ gN φ
  constructor
  · -- element computable ⟹ map computable: reindex by the single-step code `pair s 0 + 1`.
    intro helem
    have hc0p : Nat.Primrec (fun s => Nat.pair s 0 + 1) :=
      Nat.Primrec.succ.comp (primrec_id.pair (Nat.Primrec.const 0))
    have key : REPred (fun s => φ.mem (Xenum P₀ P₁ gN (Nat.pair s 0 + 1))) := helem.comp hc0p
    show REPred (fun s => φ.mem (step (P₀.X s.unpair.1) (P₁.X s.unpair.2)))
    refine REPred.of_iff (fun s => ?_) key
    have hdec : decodeList (Nat.pair s 0 + 1) = [s] := by
      rw [decodeList_succ, unpair_pair_fst, unpair_pair_snd, decodeList_zero]
    have hcons : gN (Nat.pair s 0 + 1) = 1 := by
      rw [hgN, hdec]
      show (stepFun [(P₀.X s.unpair.1, P₁.X s.unpair.2)]
        : Set (ApproximableMap V₀ V₁)).Nonempty
      rw [stepFun_singleton]
      exact (step_mem (P₀.mem_X _) (P₁.mem_X _)).2
    rw [hbridge (Nat.pair s 0 + 1), hdec]
    constructor
    · intro hRs _ e he; rw [List.mem_singleton] at he; subst he; exact hRs
    · intro h; exact h hcons s (List.mem_singleton.mpr rfl)
  · -- map computable ⟹ element computable: guard the bounded-`∀` by the decidable `gN c = 1`.
    intro hmap
    have hR' : REPred (fun s => φ.mem (step (P₀.X s.unpair.1) (P₁.X s.unpair.2))) := hmap
    have hforall : REPred (fun c => ∀ e ∈ decodeList c,
        φ.mem (step (P₀.X e.unpair.1) (P₁.X e.unpair.2))) := hR'.forall_mem_decodeList
    have hne1 : REPred (fun c => ¬ gN c = 1) :=
      ((RecDecidable.natEq hgNp (Nat.Primrec.const 1)).not).re
    refine REPred.of_iff (fun c => ?_) (hne1.or hforall)
    rw [hbridge c]; exact Decidable.imp_iff_not_or
end Scott1980.Neighborhood
