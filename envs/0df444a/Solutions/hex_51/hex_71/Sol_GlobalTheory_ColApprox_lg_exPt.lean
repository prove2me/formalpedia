-- Prove2me | solution 1 for GlobalTheory.ColApprox.lg_exPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:00.743224+00:00
-- url     : https://prove2.me/submissions/eb92490e-108e-449c-9058-7f0ff67953c6

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_ae.hex_01.Thm_GlobalTheory_FGDepth_isExp_expOf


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
variable {v : AddValuation C (WithTop ℝ)} (L : LogFGL v d)
namespace GlobalTheory.ColApprox
theorem _root_.solution {w : Fin d → MvPowerSeries τ C} (hw : NC w) (e : Fin d) : subst (exPt L w) (L.lg e) = w e := by
  have hs := hasSubst_of_constantCoeff_zero hw
  unfold exPt
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (isExp_expOf L).1) hs, (isExp_expOf L).2, subst_X hs]
end GlobalTheory.ColApprox
