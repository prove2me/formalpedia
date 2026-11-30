-- Prove2me | solution 1 for ColomboGeneralK2.Odd.central_split_strict_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:13.633253+00:00
-- url     : https://prove2.me/submissions/38436d73-34d7-4157-9f9b-203978750171

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
import Theorems.hex_bf.hex_74.Thm_ColomboGeneralK2_Odd_central_split_strict

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m r : Nat} {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x) :
    CentralSplitStrictTarget r x := by
  intro t ht
  exact central_split_strict hm hmr hx ht
end ColomboGeneralK2.Odd
