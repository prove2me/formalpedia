-- Prove2me | solution 1 for Montgomery.card_fibre
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:51:35.602801+00:00
-- url     : https://prove2.me/submissions/0fbb6426-5c3f-4b15-aa64-fbc2c15f9c26

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution {T : Finset (V × Fin r)} (hT : (blowUp G r).IsClique (T : Set (V × Fin r)))
    (x : V) : #{i | (x, i) ∈ T} = if x ∈ T.image Prod.fst then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    rw [card_eq_one]
    refine ⟨a.2, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have := (hT hi ha fun h => hne (congrArg Prod.snd h)).2
      exact G.irrefl this
    · rintro rfl
      exact ha
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    exact hx (mem_image.2 ⟨_, hi, rfl⟩)
end Montgomery
