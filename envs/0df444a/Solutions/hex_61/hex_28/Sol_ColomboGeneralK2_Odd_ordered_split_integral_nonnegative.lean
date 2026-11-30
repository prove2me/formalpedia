-- Prove2me | solution 1 for ColomboGeneralK2.Odd.ordered_split_integral_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:37.020217+00:00
-- url     : https://prove2.me/submissions/8a2811b0-d0bd-4360-b736-d6420b5e862b

import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Theorems.hex_4a.hex_73.Thm_ColomboGeneralK2_Odd_PairedSplitNonnegative_groupedSplitMatrix_det_nonnegative
import Theorems.hex_f7.hex_c4.Thm_ColomboGeneralK2_Odd_measurableSet_orderedChamber


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    OrderedSplitIntegralNonnegativeTarget r x := by
  intro hSplit
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_orderedChamber m)] with t ht
  exact hSplit.groupedSplitMatrix_det_nonnegative ht
end ColomboGeneralK2.Odd
