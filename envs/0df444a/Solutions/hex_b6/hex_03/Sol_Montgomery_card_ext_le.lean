-- Prove2me | solution 1 for Montgomery.card_ext_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:12:23.838507+00:00
-- url     : https://prove2.me/submissions/843e9a67-5bd7-4373-81df-18c45192dbdc

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (t : Finset V) (i : Fin r) :
    #(ext G part t i) ≤ n := by
  rw [← hD.card_part i]
  exact card_le_card (filter_subset _ _)
end Montgomery
