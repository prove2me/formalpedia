-- Prove2me | solution 1 for GlobalTheory.T.local_ring_ess_finite_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:34.022484+00:00
-- url     : https://prove2.me/submissions/9e5079ff-3fdf-45ec-8b71-f4dfbd112c6e

import Mathlib
import Definitions.hex_c3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingEssFiniteType
import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_ba.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingEssFiniteTypeStatement
import Theorems.hex_1f.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_essFiniteType_locRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [Fintype B] (J : B → Type) [∀ k, Fintype (J k)] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (w : (Σ k, J k) → K) (W : Ideal (MRing J)) (c : ∀ k, J k), (mCoordIdeal w).IsPrime → W.IsPrime → mCoordIdeal w ≤ W → (∀ k, (X ⟨k, c k⟩ : MRing J) ∉ W) → ∀ [Algebra (ZMod p) (locRing (mCoordIdeal w) W)], Algebra.EssFiniteType (ZMod p) (locRing (mCoordIdeal w) W) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.GeoDeg.essFiniteType_locRing | exact GlobalTheory.CompanionTheory.Ar.GeoDeg.essFiniteType_locRing | (intros; apply GlobalTheory.CompanionTheory.Ar.GeoDeg.essFiniteType_locRing <;> assumption)
end _root_.GlobalTheory.T
