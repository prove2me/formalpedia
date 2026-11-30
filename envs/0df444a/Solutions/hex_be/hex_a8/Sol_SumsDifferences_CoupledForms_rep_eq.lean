-- Prove2me | solution 1 for SumsDifferences.CoupledForms.rep_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:19.334818+00:00
-- url     : https://prove2.me/submissions/dc5c1812-21ac-4b54-bb14-23afffc1ec3c

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {p : G × G} (hp : p ∈ Γ) : rep Γ (p.1 - p.2) = p := by
  have h : ∃ p' ∈ Γ, p'.1 - p'.2 = p.1 - p.2 := ⟨p, hp, rfl⟩
  rw [rep, dif_pos h]
  exact hinj _ h.choose_spec.1 _ hp h.choose_spec.2
end SumsDifferences.CoupledForms
