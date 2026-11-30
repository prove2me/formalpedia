-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.sesq_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:36:13.862798+00:00
-- url     : https://prove2.me/submissions/4e9305da-b7ce-4dfb-aa59-e136ebf9f816

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_trace_mul_sesq
import Theorems.hex_1b.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_expand_dual
import Theorems.hex_22.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_expand_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
theorem _root_.solution (D : Datum H) (a : 𝓞 E) (x y : D.La) :
    sesq D (a • x) y = (a : E) * sesq D x y := by
  classical
  conv_rhs => rw [HT.LatTest.expand_dual ((a : E) * sesq D x y)]
  rw [sesq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (a : E) * sesq D x y * integralBasis E k =
      ((RingOfIntegers.basis E k * a : 𝓞 E) : E) * sesq D x y := by
    rw [integralBasis_apply]
    push_cast
    ring
  rw [e1, trace_mul_sesq, Rat.smul_def, mul_smul]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
