-- Prove2me | solution 1 for Montgomery.zPair_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:13:41.911081+00:00
-- url     : https://prove2.me/submissions/4911ec55-96a4-413b-b07b-93f614a53657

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
theorem _root_.solution {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : zPair r G x y = 0 := by
  unfold zPair
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro K hK ⟨hx, hy⟩
  exact h ((SimpleGraph.mem_cliqueFinset_iff.1 hK).1 hx hy hne)
end Montgomery
