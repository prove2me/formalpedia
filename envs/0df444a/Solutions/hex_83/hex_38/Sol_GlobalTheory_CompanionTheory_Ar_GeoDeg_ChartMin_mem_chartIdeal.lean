-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin.mem_chartIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:37:32.33225+00:00
-- url     : https://prove2.me/submissions/414e3ac2-025f-40ad-a66a-154c5a07b8df

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_35.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogPrimeMemDivisorSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin
theorem _root_.solution {w : (Σ k, J k) → K} {c : ∀ k, J k} {hc : ∀ k, w ⟨k, c k⟩ ≠ 0} {U : Ideal (MRing J)}
    {r : chartRingZ w c} : r ∈ chartIdeal w c hc U ↔ (r : K) ∈ chartPrime w c U :=
  Iff.rfl
end GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin
