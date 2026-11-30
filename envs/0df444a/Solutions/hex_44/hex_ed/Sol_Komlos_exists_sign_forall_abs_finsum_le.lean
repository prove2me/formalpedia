-- Prove2me | solution 1 for Komlos.exists_sign_forall_abs_finsum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:44:18.651278+00:00
-- url     : https://prove2.me/submissions/ca54bfd8-7143-45d6-879a-c3610151839c

import Definitions.hex_5c.hex_17.Def_Komlos
import Definitions.hex_45.hex_65.Def_Komlos_Solution
import Theorems.hex_3e.hex_9a.Thm_Hypergraph_exists_isColouring_forall_abs_finsum_le


set_option autoImplicit true
open Hypergraph
open Komlos
namespace Komlos
theorem _root_.solution {α : Type*} {H : Hypergraph α} {t : ℕ}
    (hV : V(H).Finite) (hdeg : ∀ x ∈ V(H), {e ∈ E(H) | x ∈ e}.ncard ≤ t) :
    ∃ χ : α → ℝ, (∀ x, χ x = 1 ∨ χ x = -1) ∧
      ∀ e ∈ E(H), |∑ᶠ x ∈ e, χ x| ≤ 36 * Real.sqrt t :=
  exists_isColouring_forall_abs_finsum_le hV hdeg
end Komlos
