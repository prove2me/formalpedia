-- Prove2me | solution 1 for BrooksColouring.colorable_of_cliqueFree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:10:32.558845+00:00
-- url     : https://prove2.me/submissions/b818701e-b01a-449b-9666-cade13ad9e2b

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_6c.hex_18.Thm_BrooksTheorem_colorable_of_cliqueFree


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BrooksColouring
variable {V : Type*}
namespace BrooksColouring
theorem _root_.solution [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : 3 ≤ k) (hΔ : G.maxDegree ≤ k) (hK : G.CliqueFree (k + 1)) : G.Colorable k :=
  BrooksTheorem.colorable_of_cliqueFree G k hk hΔ hK
end BrooksColouring
