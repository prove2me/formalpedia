-- Prove2me | solution 1 for CompanionTheory.RgDs.kTypesAbove_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:12:03.488593+00:00
-- url     : https://prove2.me/submissions/9fea636b-be8e-4828-969a-c97a73f28730

import Definitions.hex_2a.hex_56.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_InConeRefl
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_70.hex_98.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_DiscreteSeriesSU_GapInv
import Definitions.hex_81.hex_47.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_Development
import Theorems.hex_18.hex_b5.Thm_CompanionTheory_RgDs_model_of
import Theorems.hex_9b.hex_89.Thm_CompanionTheory_DiscreteSeriesGap_GapInv_dsUnique_dec
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_9a.hex_f0.Thm_GlobalTheory_LowestKTypeDetermines_exists_ktype_of_uEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.RgDs
theorem _root_.solution (hL : ExplicitFunctionSquareIntegrable) (hK : Key) (hH : Hilb) : GlobalTheory.Dec.KTypesAbove := by
  intro n ε lam H _ _ σ hl hσ μ S hS
  obtain ⟨G, _, _, π, hπ, hc⟩ := model_of hL hK hH ε lam hl
  obtain ⟨S', hS'⟩ := GlobalTheory.LowestKTypeDetermines.exists_ktype_of_uEquiv
    (CompanionTheory.DiscreteSeriesGap.GapInv.dsUnique_dec n ε lam H σ G π hl hσ hπ) ⟨S, hS⟩
  exact hc μ S' hS'
end CompanionTheory.RgDs
