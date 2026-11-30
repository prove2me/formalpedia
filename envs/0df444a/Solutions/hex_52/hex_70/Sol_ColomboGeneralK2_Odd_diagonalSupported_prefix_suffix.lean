-- Prove2me | solution 1 for ColomboGeneralK2.Odd.diagonalSupported_prefix_suffix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:33.604693+00:00
-- url     : https://prove2.me/submissions/338a388c-ec7d-4171-b71c-e93efb3f4a83

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    {S : MonotoneColumnIntervalSupport A}
    {rows : Fin (a + b) ↪o Fin r} {cols : Fin (a + b) ↪o Fin c}
    (hsupp : DiagonalSupported S rows cols) :
    DiagonalSupported S (prefixOrderEmb rows) (prefixOrderEmb cols) ∧
      DiagonalSupported S (suffixOrderEmb rows) (suffixOrderEmb cols) := by
  exact ⟨hsupp.comp (Fin.castAddOrderEmb b), hsupp.comp (Fin.natAddOrderEmb a)⟩
end ColomboGeneralK2.Odd
