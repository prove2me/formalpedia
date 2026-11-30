-- Prove2me | solution 1 for GlobalTheory.ChartVal.expS_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:16:38.051832+00:00
-- url     : https://prove2.me/submissions/1450bc3c-d5df-418e-8904-9f08a66df64e

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermExpAddAndEvConst
import Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculusStatement
import Definitions.hex_a3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqFormalExpIffAndExistsLogStatement
import Definitions.hex_a9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ConstantCoeffInvariantPolyOperatorJetEqStatement
import Definitions.hex_91.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_InvariantPolyOperatorCopiesTransportedLawStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalChartJetRelUnitOneOnAxesStatement
import Definitions.hex_cf.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonicalGaugeDifferenceBiadditiveJetStatement
import Definitions.hex_c8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJetStatement
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsCanonicalGaugeSubBiadditiveStatement
import Definitions.hex_da.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueCopiesGaugeIndependentStatement
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartVal
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.ChartVal
theorem _root_.solution [Algebra ℚ k] {n : ℕ} : FB.expS k (0 : PS k n d) = 1 := by
  unfold FB.expS
  have hs : PowerSeries.HasSubst (0 : PS k n d) := PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  ext e
  rw [PowerSeries.coeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro j hj
    simp [hj]
end GlobalTheory.ChartVal
