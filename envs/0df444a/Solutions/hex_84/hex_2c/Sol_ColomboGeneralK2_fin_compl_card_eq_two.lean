-- Prove2me | solution 1 for ColomboGeneralK2.fin_compl_card_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:30.111664+00:00
-- url     : https://prove2.me/submissions/e56b6c55-1c3c-4086-a9fa-f45d045f2761

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat} (S : Finset (Fin (m + 2)))
    (hs : S.card = m) : Sᶜ.card = 2 := by
  rw [Finset.card_compl, Fintype.card_fin, hs]
  omega
end ColomboGeneralK2
