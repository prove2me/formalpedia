-- Prove2me | solution 1 for Montgomery.card_sdiff_nbrIn_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:46:13.61419+00:00
-- url     : https://prove2.me/submissions/932ece43-9bd9-475a-93fe-a131d32d6aa3

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_ef.hex_c2.Thm_Montgomery_nbrIn_subset

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (v : V) (l : Fin r)
    (hl : l ≠ part v) : (#(P part l \ nbrIn G part v l) : ℝ) ≤ δ * n := by
  rw [card_sdiff_of_subset (nbrIn_subset v l), Nat.cast_sub (card_le_card (nbrIn_subset v l)),
    hD.card_part l]
  have := hD.deg v l hl
  linarith
end Montgomery
