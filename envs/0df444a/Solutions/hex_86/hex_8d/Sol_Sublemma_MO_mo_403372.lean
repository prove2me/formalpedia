-- Prove2me | solution 1 for Sublemma.MO.mo_403372
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:31.604948+00:00
-- url     : https://prove2.me/submissions/d806a1fc-98cc-44f3-953d-5a450edad94f

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto
import Definitions.hex_fb.hex_f8.Def_Sublemma_Defs_mo_403372

set_option autoImplicit false

open Sublemma.Defs.mo_403372
open Problem

theorem cnt403372 (p : ℕ) [NeZero p] (a b : ZMod p) (hab : a ≠ b) :
    (Finset.univ.filter fun u : ZMod p => u ≠ a ∧ u ≠ b).card = p - 2 := by
  have h : (Finset.univ.filter fun u : ZMod p => u ≠ a ∧ u ≠ b) = (Finset.univ.erase a).erase b := by
    ext u
    simp [and_comm]
  rw [h, Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, ZMod.card]
  omega

theorem solution : ∀ (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (a b : ZMod p) (c d : ZMod q), a ≠ b → c ≠ d →
    (survivors p q hpq a b c d).card = (p-2)*(q-2) := by
  intro p q _ _ hpq a b c d hab hcd
  unfold survivors
  rw [← cnt403372 p a b hab, ← cnt403372 q c d hcd, ← Finset.card_product]
  apply Finset.card_bij (fun x _ => ZMod.chineseRemainder hpq x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    tauto
  · intro x _ y _ h
    exact (ZMod.chineseRemainder hpq).injective h
  · intro y hy
    refine ⟨(ZMod.chineseRemainder hpq).symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      RingEquiv.apply_symm_apply] at hy ⊢
    tauto
