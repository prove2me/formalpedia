-- Prove2me | solution 1 for GlobalTheory.FrameAdjUp.psJet_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:31:04.023854+00:00
-- url     : https://prove2.me/submissions/ae850c2c-6d5d-45e5-9ce8-1dff75047cea

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
import Theorems.hex_56.hex_2a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_psTrunc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
namespace GlobalTheory.FrameAdjUp
theorem _root_.solution {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] (f : MvPowerSeries κ S)
    (hf : MvPowerSeries.constantCoeff f = 1) : psJet 0 f = 1 := by
  have hc : MvPolynomial.constantCoeff (psTrunc 0 f) = 1 := by
    rw [MvPolynomial.constantCoeff_eq, GermFun.coeff_psTrunc _ _ _ (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  unfold psJet
  rw [← map_one (Ideal.Quotient.mk (orig S κ ^ (0 + 1)))]
  refine Ideal.Quotient.eq.2 ?_
  have := sub_const_mem_orig (psTrunc 0 f)
  rw [hc, map_one] at this
  rwa [zero_add, pow_one]
end GlobalTheory.FrameAdjUp
