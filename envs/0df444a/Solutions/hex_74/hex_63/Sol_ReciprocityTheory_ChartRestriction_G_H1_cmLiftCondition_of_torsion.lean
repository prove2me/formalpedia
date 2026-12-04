-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.cmLiftCondition_of_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:42:37.391935+00:00
-- url     : https://prove2.me/submissions/dfb98485-ac68-4d86-baa2-159fdfdca051

import Definitions.hex_d1.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCPf
import Definitions.hex_bd.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaBarEnum
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_c9.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCFinal
import Theorems.hex_03.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_H1_cmLiftCondition_of_dimSplit
import Theorems.hex_98.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_galois_fixed_adelic_matrices_descend
import Theorems.hex_02.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_H1_levelFrame_of_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.DVR
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (hL : ReciprocityTheory.ChartRestriction.G.Out.Laws) (h1c : PositiveValuationMaximalIdeal) (hTW : TWStatement)
    (hU : UUStatement) (hC : CanonLiftFixStatement) (hdim : DimSplitStatement) : OneCStatement :=
  cmLiftCondition_of_dimSplit hL h1c (levelFrame_of_laws hL) (galois_fixed_adelic_matrices_descend hL hTW) hU hC hdim
end ReciprocityTheory.ChartRestriction.G.H1
