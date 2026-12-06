-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_D_gaussAbs_eq_7c447eb147bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:02.451974+00:00
-- url     : https://prove2.me/submissions/0f1b7d03-6821-4cf9-9206-810a27075311

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_2b.hex_78.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TotalDegreeLinSubstLe
import Definitions.hex_6f.hex_2a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FormHeightGen
import Definitions.hex_fe.hex_2c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormOfIntegralVersion
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Definitions.hex_ee.hex_ac.Def_ReciprocityTheory_SemistableReduction_SJCoreD
import Definitions.hex_e0.hex_1e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FormHeightOneEq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open MvPolynomial NumberField Matrix GlobalTheory.ChowHt GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.D
namespace ChowFormHeightComparison₂.CF.D
theorem _root_.solution {K : Type} [Field K] [NumberField K] {ι : Type} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (f : MvPolynomial ι K) :
    ReciprocityTheory.MultiplicativeHeights.gaussAbs (FinitePlace.equivHeightOneSpectrum.symm v) f = gaussNorm v f := by
  unfold ReciprocityTheory.MultiplicativeHeights.gaussAbs gaussNorm
  congr 2
  funext s
  apply NNReal.eq
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  show ((‖(FinitePlace.embedding v) (coeff s f)‖).toNNReal : ℝ) = HeightOneSpectrum.adicAbv K v (coeff s f)
  rw [FinitePlace.norm_embedding]
  exact Real.coe_toNNReal _ (AbsoluteValue.nonneg _ _)
end ChowFormHeightComparison₂.CF.D
