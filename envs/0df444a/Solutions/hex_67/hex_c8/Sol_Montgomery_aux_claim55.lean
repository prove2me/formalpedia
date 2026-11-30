-- Prove2me | solution 1 for Montgomery.aux_claim55
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:32:17.164685+00:00
-- url     : https://prove2.me/submissions/d508e3cb-47c3-46ae-8ba5-1ff950f9fa98

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (n r W : ℝ) (hW : W ≠ 0) (hr : r ≠ 0) :
    2 * (n - W / r) * (6 * n * r ^ 2 / W ^ 2) = 12 * n ^ 2 * r ^ 2 / W ^ 2 - 12 * n * r / W := by
  field_simp
  ring
end Montgomery
