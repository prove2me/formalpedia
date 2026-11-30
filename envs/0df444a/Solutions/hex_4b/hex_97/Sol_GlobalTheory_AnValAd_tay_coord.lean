-- Prove2me | solution 1 for GlobalTheory.AnValAd.tay_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:46:52.507152+00:00
-- url     : https://prove2.me/submissions/4255df36-711f-43ac-9bd5-1c739d9a238a

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_3b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjReadingOne
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_b4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameAdjointnessSeriesTrivial
import Theorems.hex_57.hex_c0.Thm_GlobalTheory_JetLinSub_tay_coord
import Theorems.hex_30.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_coeff_tay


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnValAd
namespace GlobalTheory.AnValAd
theorem _root_.solution {g : ℕ} (c : ℂ) (k : Fin g) :
    tay (fun v : Fin g → ℂ => c * v k) 0 = MvPowerSeries.C c * MvPowerSeries.X ((0 : Fin 1), k) := by
  ext n
  rw [MvPowerSeries.coeff_C_mul, ← GlobalTheory.JetLinSub.tay_coord k, coeff_tay, coeff_tay]
  unfold mD lD
  have hf : (fun v : Fin g → ℂ => c * v k) = c • (fun v : Fin g → ℂ => v k) := by
    funext v
    simp [smul_eq_mul]
  rw [hf, iteratedFDeriv_const_smul_apply (by fun_prop)]
  simp [smul_eq_mul, mul_div_assoc]
end GlobalTheory.AnValAd
