-- Prove2me | solution 1 for ColomboGeneralK2.Odd.odd_determinant_positive_of_paired_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:37.543603+00:00
-- url     : https://prove2.me/submissions/b651e6d9-391d-4563-b8b4-9436f1e330dd

import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Theorems.hex_ca.hex_f8.Thm_ColomboGeneralK2_Odd_odd_pfaffian_sign_target
import Theorems.hex_3a.hex_6d.Thm_ColomboGeneralK2_Odd_oddDeterminantPositive_of_pfaffianSign


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m r : Nat}
    {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x)
    (hSplit : PairedSplitNonnegative r x) :
    0 < (powerDifference x (2 * r + 1)).det := by
  exact oddDeterminantPositive_of_pfaffianSign r x
    (odd_pfaffian_sign_target x) hm hmr hx hSplit
end ColomboGeneralK2.Odd
