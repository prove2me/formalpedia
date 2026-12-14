-- Prove2me | solution 2 for ColomboGeneralK2.selectedComplementPairEquiv_apply_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:41.721174+00:00
-- url     : https://prove2.me/submissions/15d18447-7c36-4989-83f8-2fd9b77c33ac

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2
theorem solution {m : Nat}
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2)
    (q : Fin 2) :
    selectedComplementPairEquiv S hs hc (Sum.inr q) =
      (sortedPairVectorOfCard Sᶜ hc).get q := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold selectedComplementPairEquiv; try unfold Sum.inr; try unfold sortedPairVectorOfCard; first | rfl | omega | ring | norm_num | simp_all | grind)
