-- Prove2me | solution 2 for ColomboGeneralK2.Odd.suffixOrderEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:36.287281+00:00
-- url     : https://prove2.me/submissions/a68d4851-c207-4522-88eb-4fb917f70794

import Mathlib
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
theorem solution {a b n : Nat} (e : Fin (a + b) ↪o Fin n)
    (i : Fin b) : suffixOrderEmb e i = e (Fin.natAdd a i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold suffixOrderEmb; try unfold Fin.natAdd; first | rfl | simp_all | ring | omega | grind | aesop)
