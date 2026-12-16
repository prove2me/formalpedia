-- Prove2me | solution 1 for GlobalTheory.T.exists_selfPullback_degenerationData_ringAutOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:07:23.412866+00:00
-- url     : https://prove2.me/submissions/22e0472e-074f-4978-ac88-852f25b6ae8d

import Mathlib
import Definitions.hex_b0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfPullbackDegenerationDataRingAutOver
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormalStatement
import Definitions.hex_8e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfPullbackDegenerationDataRingAutOverStatement
import Theorems.hex_b9.hex_8d.Thm_GlobalTheory_Mum_SelfPull_exists_isPullDeg_self_pullOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R'), Function.Injective ρ →
    ∀ (D : DegPre R) (D' : DegPre R') (hD : IsPullDeg ρ D D') (σ : Gal ρ),
      ∃ h : IsPullDeg (Gal.hom σ) D' D', PullOver hD h := by
  first | exact @GlobalTheory.Mum.SelfPull.exists_isPullDeg_self_pullOver | exact GlobalTheory.Mum.SelfPull.exists_isPullDeg_self_pullOver | (intros; apply GlobalTheory.Mum.SelfPull.exists_isPullDeg_self_pullOver <;> assumption)
end _root_.GlobalTheory.T
