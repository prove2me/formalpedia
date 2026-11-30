-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_of_continuousOn_91329b8a5998
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:19:02.968333+00:00
-- url     : https://prove2.me/submissions/37138a56-c43a-4ba2-ab2f-c6b0c0e518ca

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution (A : FinHolAtlas D X) (Φ : Fin D → LocPot X)
    (hΦ : ∀ k, IsPotential A (Φ k)) (w : X → ℝ)
    (hw : ∀ j, ContinuousOn (fun y => w ((A.chart j).symm y)) (A.chart j).target) :
    MIntegrable A Φ w := by
  intro j K hKt hK
  exact (((hw j).mul (ReciprocityTheory.AnForm.M.locDensCont A Φ hΦ j)).mono hKt).integrableOn_compact hK
end GroundTheory.Heights₂.Heights.AnalyticLimit
