-- Prove2me | solution 1 for GlobalTheory.ColApprox.subst_substOnePointPowerSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:59:30.68151+00:00
-- url     : https://prove2.me/submissions/37d99425-74c0-43bb-a93a-c3eaf5f27dd3

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_6e.hex_a5.Thm_GlobalTheory_ColApprox_nc1
import Theorems.hex_f5.hex_74.Thm_GlobalTheory_ChartBilin_nc1
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
namespace GlobalTheory.ColApprox
theorem _root_.solution {φ : τ → MvPowerSeries τ' C} (hφ : HasSubst φ) {a : Fin d → MvPowerSeries τ C} (ha : NC a)
    (f : PS C 1 d) : subst φ (ev1 a f) = ev1 (fun i => subst φ (a i)) f := by
  unfold ev1
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (nc1 ha)) hφ]
  congr 1
  funext ⟨j, i⟩
  fin_cases j; rfl
end GlobalTheory.ColApprox
