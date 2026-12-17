-- Prove2me | solution 1 for GlobalTheory.T.chernForm_integrable_complexPoints_of_chernWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:40:25.089224+00:00
-- url     : https://prove2.me/submissions/e9abbdb8-ed30-47e5-9606-cb7597662262

import Mathlib
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormIntegrableComplexPointsOfChernWeil
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_9e.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointThree_9b6de36c8751b777
import Definitions.hex_61.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormIntegrableComplexPointsOfChernWeilStatement
import Theorems.hex_eb.hex_61.Thm_GlobalTheory_GoodMetric_hasChernIntegral_top_of_chernWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ChernWeilNumbers → ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricOn E ⊤ H → ∀ R : MvPolynomial (ι × ℕ) ℝ, ∃ t : ℝ, HasChernIntegral E ⊤ H R t := by
  first | exact @GlobalTheory.GoodMetric.hasChernIntegral_top_of_chernWeil | exact GlobalTheory.GoodMetric.hasChernIntegral_top_of_chernWeil | (intros; apply GlobalTheory.GoodMetric.hasChernIntegral_top_of_chernWeil <;> assumption)
end _root_.GlobalTheory.T
