-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:33:23.674668+00:00
-- url     : https://prove2.me/submissions/a4c3dc66-750e-4c47-ab66-297c81277eb2

import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_8d.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CharMain
import Definitions.hex_8a.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_Imports
import Theorems.hex_a2.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_char_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hx : Ext.All) : CharStatement :=
  ChA.char_main hx
end ReciprocityTheory.ChartRestriction.G.I2
