-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.AnMono.isSingWeight_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:36.307883+00:00
-- url     : https://prove2.me/submissions/9981fe0b-abcd-4924-980f-79e03c487e52

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Theorems.hex_f4.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_one_le_log_rW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.AnMono
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.PB.AnMono
theorem _root_.solution (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ)
    (hs : ∀ y, logNormSec L s y ≤ 0) (th : LocPot X) (ph : X → ℝ) {C₅ C₅' : ℝ} (hC : C₅ ≤ C₅')
    (h : IsSingWeight A L s th ph C₅) : IsSingWeight A L s th ph C₅' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun y hy => ?_⟩
  obtain ⟨h5, h6⟩ := h4 y hy
  have hl := one_le_log_rW L s hs y
  constructor
  · nlinarith
  · linarith
end GlobalTheory.CompanionTheory.Ar.PB.AnMono
