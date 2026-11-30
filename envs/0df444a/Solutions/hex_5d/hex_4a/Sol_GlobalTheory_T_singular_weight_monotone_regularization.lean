-- Prove2me | solution 1 for GlobalTheory.T.singular_weight_monotone_regularization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:38:32.976517+00:00
-- url     : https://prove2.me/submissions/aaf4524b-09fe-4b62-9568-661c800e63f8

import Mathlib
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Theorems.hex_7c.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_PB_enlarging_constants_smooth_members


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Θ : LocPot X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X), IsPotential A L → IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) → IsPotential A Θ → IsPosPot A Θ → (∀ th ph C₅ C₅', C₅ ≤ C₅' → IsSingWeight A L s th ph C₅ → IsSingWeight A L s th ph C₅') ∧ (∀ th ph phT C t₀ C' t₀', |C| ≤ C' → 0 < t₀' → t₀' ≤ t₀ → t₀' ≤ Real.exp (-1) → IsRegFamily A Θ L s th ph phT C t₀ → IsPotential A th → IsRegFamily A Θ L s th ph phT C' t₀') ∧ ∀ th u, IsPotential A th → A.Smooth u → IsPsh A (th + LocPot.ofFun u) → ∃ C₀, IsSingWeight A L s th u C₀ ∧ IsRegFamily A Θ L s th u (fun _ => u) C₀ (Real.exp (-Real.exp 1)) ∧ IsRegFamilyC2 A s u (fun _ => u) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.enlarging_constants_smooth_members | exact GlobalTheory.CompanionTheory.Ar.PB.enlarging_constants_smooth_members | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.enlarging_constants_smooth_members <;> assumption)
end _root_.GlobalTheory.T
