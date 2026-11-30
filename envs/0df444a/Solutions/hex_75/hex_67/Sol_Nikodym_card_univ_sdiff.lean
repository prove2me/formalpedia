-- Prove2me | solution 1 for Nikodym.card_univ_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:33:37.052631+00:00
-- url     : https://prove2.me/submissions/2929db77-db7b-4a5e-8086-c4fcd2aab2f1

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion

set_option autoImplicit true
open Nikodym
open scoped Classical
namespace Nikodym
theorem _root_.solution {F : Type*} [Fintype F] {h : ℕ} (P : Finset (Fin h → F)) :
    (Finset.univ \ P).card = Fintype.card F ^ h - P.card := by
  rw [Finset.card_univ_sdiff, Fintype.card_fun, Fintype.card_fin]
end Nikodym
