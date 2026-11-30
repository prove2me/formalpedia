-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isSmoothHerm_blockLine_5ca015ccb7d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:55.017532+00:00
-- url     : https://prove2.me/submissions/540769ab-ee1e-49a1-99b2-3dcc92a19ff9

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
variable {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
theorem _root_.solution {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) (b : Fin 2) :
    IsSmoothHerm (blockLine m b) := by
  have hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (Σ k, FinTwoTypeFamily κ k) → ℂ => fun p : Ix κ => z ⟨b, p.2⟩) :=
    contDiff_pi.2 fun p => contDiff_apply ℝ ℂ (⟨b, p.2⟩ : Σ k, FinTwoTypeFamily κ k)
  exact hm.comp hL.contDiffOn fun z hz h0 => by
    obtain ⟨i, hi⟩ := hz b
    exact hi (congrFun h0 ⟨(), i⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
