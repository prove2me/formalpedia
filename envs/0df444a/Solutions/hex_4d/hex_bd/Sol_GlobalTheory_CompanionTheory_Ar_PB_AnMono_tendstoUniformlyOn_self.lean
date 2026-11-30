-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.AnMono.tendstoUniformlyOn_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:45:32.60313+00:00
-- url     : https://prove2.me/submissions/b860b648-19ed-4275-b17d-9931daa79164

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization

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
theorem _root_.solution {α β : Type*} [UniformSpace β] (f : α → β) (p : Filter ℝ)
    (K : Set α) : TendstoUniformlyOn (fun _ : ℝ => f) f p K := by
  intro v hv
  exact Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hv
end GlobalTheory.CompanionTheory.Ar.PB.AnMono
