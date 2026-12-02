-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.colTorus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:27:45.79525+00:00
-- url     : https://prove2.me/submissions/e7a65754-c25c-4661-9b5f-a499c15fb1e0

import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ae.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PaThDiffLe
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_d2.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbel
import Definitions.hex_0f.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_EpsilonLeHalf
import Definitions.hex_59.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorus
import Definitions.hex_f4.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColEmpty
import Theorems.hex_db.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_ct_core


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
theorem _root_.solution (hx : Ext.All) (hA : PropAStatement) (hS : GSupStatement) : ColTorusStatement := by
  obtain ⟨hP, hGT, -⟩ := hx
  intro E _ _ _ X DF P I hI c hc σ x0 u hx0 hu n hn hun hc6
  exact ct_core hP hGT hA hS hI c hc σ x0 u hx0 hu n hn hun hc6
end ReciprocityTheory.ChartRestriction.G.I2
