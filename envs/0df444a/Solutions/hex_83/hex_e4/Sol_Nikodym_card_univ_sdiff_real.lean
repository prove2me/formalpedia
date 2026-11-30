-- Prove2me | solution 1 for Nikodym.card_univ_sdiff_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:41:22.651131+00:00
-- url     : https://prove2.me/submissions/807d88f7-f3a1-4d3e-9f95-0e03c2cdce5a

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Theorems.hex_75.hex_67.Thm_Nikodym_card_univ_sdiff

set_option autoImplicit true
open Nikodym
open scoped Classical
namespace Nikodym
theorem _root_.solution {F : Type*} [Fintype F] {h : ℕ} (P : Finset (Fin h → F)) :
    ((Finset.univ \ P).card : ℝ) = (Fintype.card F : ℝ) ^ h - P.card := by
  have hle : P.card ≤ Fintype.card F ^ h := by
    simpa [Fintype.card_fun, Fintype.card_fin] using P.card_le_univ
  rw [card_univ_sdiff, Nat.cast_sub hle, Nat.cast_pow]
end Nikodym
